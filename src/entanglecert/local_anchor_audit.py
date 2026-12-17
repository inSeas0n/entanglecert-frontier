"""Suite D: Strictly Read-Only Channel-1 Local Anchor Audit of `research_control/mirage.py`
(`_probe_psd_ppt`, `eig_tol = 1e-9`) vs. Zero-Tolerance Exact-Q `EntangleCert` Realified `LDL^T`.

Strict isolation guarantees:
- Opens any external `mirage.py` strictly read-only (`open(..., "r", encoding="utf-8")`) and
  executes its pure NumPy `_probe_psd_ppt` in an isolated in-memory namespace with no-op ledger
  stubs so ZERO files or `__pycache__` artifacts are ever written outside this repository.
- Verifies SHA-256 of the anchor file before and after execution (`bytes_written_outside = 0`).
- Provides a faithful synthetic parity fallback on Linux CI where the local anchor file is absent.
"""

from __future__ import annotations

import hashlib
import os
import sys
import types
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path
from typing import Any

import numpy as np

from entanglecert.ir import frac_to_str
from entanglecert.rat_ldlt import QMatrix, partial_transpose_q, verify_hermitian_psd_q


def resolve_anchor_path() -> Path:
    """Resolve optional local `mirage.py` path via env override or default home config path."""
    override = os.environ.get("ENTANGLECERT_MIRAGE_PY_PATH", "").strip()
    if override:
        return Path(override)
    return (
        Path.home()
        / ".gemini"
        / "config"
        / "tools"
        / "research-control"
        / "src"
        / "research_control"
        / "mirage.py"
    )


def _file_sha256_readonly(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while chunk := fh.read(65536):
            h.update(chunk)
    return h.hexdigest()


def _load_mirage_readonly(path: Path) -> dict[str, Any]:
    """Compile and evaluate `mirage.py` strictly in memory with zero external filesystem writes."""
    source = path.read_text(encoding="utf-8")
    mod_name = "_entanglecert_readonly_mirage"
    mod = types.ModuleType(mod_name)
    mod.__file__ = "<readonly:mirage.py>"

    # Inject ephemeral in-memory stubs for `research_control.{ledger,schema}` so importing never
    # touches disk, creates __pycache__, or opens SQLite ledgers.
    stub_pkg = types.ModuleType("research_control")
    stub_ledger = types.ModuleType("research_control.ledger")
    stub_schema = types.ModuleType("research_control.schema")

    class _NoOpLedger:
        pass

    class _NoOpRunRecord:
        pass

    stub_ledger.__dict__["ResearchLedger"] = _NoOpLedger
    stub_schema.__dict__["RunRecord"] = _NoOpRunRecord

    tracked = (mod_name, "research_control", "research_control.ledger", "research_control.schema")
    saved = {k: sys.modules.get(k) for k in tracked}
    try:
        sys.modules[mod_name] = mod
        sys.modules["research_control"] = stub_pkg
        sys.modules["research_control.ledger"] = stub_ledger
        sys.modules["research_control.schema"] = stub_schema
        code = compile(source, "<readonly:mirage.py>", "exec", dont_inherit=True)
        exec(code, mod.__dict__)  # noqa: S102 — strictly audited local read-only anchor
    finally:
        for k, prev in saved.items():
            if prev is None:
                sys.modules.pop(k, None)
            else:
                sys.modules[k] = prev
    return mod.__dict__


@dataclass
class _SyntheticMirageConfig:
    eig_tol: float = 1e-9
    feas_tol: float = 1e-8
    d_a: int | None = None
    d_b: int | None = None
    expected_trace: float | None = 1.0


@dataclass
class _SyntheticMirageResult:
    manifold: str = "psd_ppt"
    verdict: str = "LIVE"
    kill_codes: list[str] = field(default_factory=list)
    advisories: list[str] = field(default_factory=list)
    diagnostics: dict[str, Any] = field(default_factory=dict)


def _synthetic_probe_psd_ppt(
    w: np.ndarray, cfg: _SyntheticMirageConfig, res: _SyntheticMirageResult
) -> None:
    """Faithful synthetic parity mirror of `mirage.py::_probe_psd_ppt` (`eig_tol = 1e-9`)."""
    rho = np.asarray(w, dtype=np.complex128 if np.iscomplexobj(w) else np.float64)
    target_trace = float(cfg.expected_trace) if cfg.expected_trace is not None else 1.0
    herm_err = float(np.linalg.norm(rho - rho.conj().T))
    tr_err = float(abs(np.trace(rho) - target_trace))
    rho_h = 0.5 * (rho + rho.conj().T)
    eigvals = np.linalg.eigvalsh(rho_h)
    lam_min = float(eigvals[0])
    res.diagnostics["hermitian_err"] = herm_err
    res.diagnostics["trace_err"] = tr_err
    res.diagnostics["lambda_min"] = lam_min
    if (
        herm_err > cfg.feas_tol * max(1.0, target_trace)
        or tr_err > cfg.feas_tol * max(1.0, target_trace)
        or lam_min < -cfg.eig_tol * max(1.0, target_trace)
    ):
        res.kill_codes.append("PSD_INFEASIBLE")
        res.verdict = "KILLED_MIRAGE"
        return
    if cfg.d_a is not None and cfg.d_b is not None:
        da, db = cfg.d_a, cfg.d_b
        pt = rho_h.reshape(da, db, da, db).transpose(0, 3, 2, 1).reshape(da * db, da * db)
        lam_min_pt = float(np.linalg.eigvalsh(0.5 * (pt + pt.conj().T))[0])
        res.diagnostics["lambda_min_pt"] = lam_min_pt
        if lam_min_pt < -cfg.eig_tol * max(1.0, target_trace):
            res.kill_codes.append("PPT_INFEASIBLE")
            res.verdict = "KILLED_MIRAGE"


def _build_boundary_choi_q(lam_min_q: Fraction) -> tuple[QMatrix, np.ndarray]:
    """Build exact-Q unit-trace 4x4 diagonal boundary-indefinite Choi/PPT test matrix
    with eigenvalues `[lam_min_q, 1/3, 1/3, 1/3 - lam_min_q]`.
    """
    d0 = lam_min_q
    d1 = Fraction(1, 3)
    d2 = Fraction(1, 3)
    d3 = Fraction(1, 3) - lam_min_q
    z = Fraction(0)
    M_q: QMatrix = [
        [d0, z, z, z],
        [z, d1, z, z],
        [z, z, d2, z],
        [z, z, z, d3],
    ]
    M_f = np.array([[float(x) for x in row] for row in M_q], dtype=np.float64)
    return M_q, M_f


def _build_boundary_pt_mirage_q(eps_q: Fraction) -> tuple[QMatrix, np.ndarray]:
    """Build exact-Q unit-trace 4x4 PSD 2-qubit state whose partial transpose has
    exact minimum eigenvalue `-eps_q` (via `p1=p2=1/4, c = 1/4 + eps_q`, `p0=p3=1/4`).
    Since `c^2 = (1/4 + eps)^2 > 1/16 = p1*p2`, PT fails by `-eps_q`, while `rho` itself
    has `00/11` block eigenvalues `1/4 +- (1/4 + eps)` -> choose `p0=p3=3/8, p1=p2=1/8, c=1/8 + eps`
    so `rho` is strictly PSD (`3/8 - (1/8+eps) = 1/4 - eps > 0`) while `rho^Gamma` has eigenvalue `-eps`!
    """
    z = Fraction(0)
    p0 = Fraction(3, 8)
    p1 = Fraction(1, 8)
    c = Fraction(1, 8) + eps_q
    M_q: QMatrix = [
        [p0, z, z, c],
        [z, p1, z, z],
        [z, z, p1, z],
        [c, z, z, p0],
    ]
    M_f = np.array([[float(x) for x in row] for row in M_q], dtype=np.float64)
    return M_q, M_f


def run_channel1_mirage_audit(anchor_path: Path | None = None) -> dict[str, Any]:
    """Execute strictly read-only Suite D Channel-1 audit of `mirage.py::_probe_psd_ppt`."""
    target = anchor_path if anchor_path is not None else resolve_anchor_path()
    live_available = target.is_file()
    sha_before = _file_sha256_readonly(target) if live_available else None

    if live_available:
        ns = _load_mirage_readonly(target)
        MirageConfig = ns["MirageConfig"]
        MirageResult = ns["MirageResult"]
        probe_fn = ns["_probe_psd_ppt"]
        mode = "live_readonly_anchor"
    else:
        MirageConfig = _SyntheticMirageConfig
        MirageResult = _SyntheticMirageResult
        probe_fn = None
        mode = "synthetic_ci_parity"

    cases = [
        ("psd_boundary_neg_1e-10", "psd", Fraction(-1, 10**10), False),
        ("psd_boundary_neg_1e-8", "psd", Fraction(-1, 10**8), False),
        ("psd_boundary_neg_1e-6", "psd", Fraction(-1, 10**6), False),
        ("ppt_boundary_neg_1e-10", "ppt", Fraction(1, 10**10), False),
        ("ppt_boundary_neg_1e-8", "ppt", Fraction(1, 10**8), False),
        ("ppt_boundary_neg_1e-6", "ppt", Fraction(1, 10**6), False),
        ("psd_exact_zero_control", "psd", Fraction(0), True),
        ("psd_strict_pos_1e-6_control", "psd", Fraction(1, 10**6), True),
    ]

    rows: list[dict[str, Any]] = []
    mirage_false_passes = 0
    exact_q_false_passes = 0

    for name, kind, param, expected_feasible in cases:
        if kind == "psd":
            M_q, M_f = _build_boundary_choi_q(param)
            d_a, d_b = None, None
        else:
            M_q, M_f = _build_boundary_pt_mirage_q(param)
            d_a, d_b = 2, 2

        if live_available and probe_fn is not None:
            cfg = MirageConfig(d_a=d_a, d_b=d_b, expected_trace=1.0)
            res = MirageResult(manifold="psd_ppt", verdict="LIVE")
            probe_fn(M_f, None, cfg, res)
            mirage_passed = len(res.kill_codes) == 0
            mirage_kills = list(res.kill_codes)
            eig_tol_used = float(cfg.eig_tol)
        else:
            cfg = _SyntheticMirageConfig(d_a=d_a, d_b=d_b, expected_trace=1.0)
            res = _SyntheticMirageResult()
            _synthetic_probe_psd_ppt(M_f, cfg, res)
            mirage_passed = len(res.kill_codes) == 0
            mirage_kills = list(res.kill_codes)
            eig_tol_used = float(cfg.eig_tol)

        psd_v = verify_hermitian_psd_q(M_q)
        if d_a is not None and d_b is not None:
            pt_re, pt_im = partial_transpose_q(M_q, None, d_a, d_b, subsystem=1)
            pt_v = verify_hermitian_psd_q(pt_re, pt_im)
            exact_q_passed = psd_v.is_psd and pt_v.is_psd
            exact_reason = (
                "ok" if exact_q_passed else (pt_v.reason if not pt_v.is_psd else psd_v.reason)
            )
            witness_quad = (
                pt_v.counterexample_quad if not pt_v.is_psd else psd_v.counterexample_quad
            )
        else:
            exact_q_passed = psd_v.is_psd
            exact_reason = psd_v.reason
            witness_quad = psd_v.counterexample_quad

        if not expected_feasible and mirage_passed:
            mirage_false_passes += 1
        if not expected_feasible and exact_q_passed:
            exact_q_false_passes += 1

        rows.append(
            {
                "case": name,
                "kind": kind,
                "exact_param": frac_to_str(param),
                "expected_feasible": expected_feasible,
                "mirage_eig_tol": eig_tol_used,
                "mirage_float64_passed": mirage_passed,
                "mirage_kill_codes": mirage_kills,
                "entanglecert_exact_q_passed": exact_q_passed,
                "entanglecert_reason": exact_reason,
                "entanglecert_witness_quad": frac_to_str(witness_quad)
                if witness_quad is not None
                else "none",
                "boundary_cliff_caught": (not expected_feasible)
                and mirage_passed
                and (not exact_q_passed),
            }
        )

    sha_after = _file_sha256_readonly(target) if live_available else None
    readonly_integrity_ok = (sha_before == sha_after) if live_available else True

    return {
        "schema": "entanglecert-channel1-audit-v1",
        "mode": mode,
        "anchor_filename": target.name,
        "readonly_integrity_verified": readonly_integrity_ok,
        "anchor_sha256_prefix": sha_before[:16] if sha_before else "synthetic",
        "total_cases": len(rows),
        "mirage_float64_false_passes": mirage_false_passes,
        "entanglecert_exact_q_false_passes": exact_q_false_passes,
        "boundary_cliffs_caught": sum(1 for r in rows if r["boundary_cliff_caught"]),
        "cases": rows,
    }
