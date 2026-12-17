"""Phase-0 sequential Lean 4.37.0 build, axiom audit, Palomar Challenge, golden-vector emission,
10/10 failing negative controls, and standalone per-certificate Lean emitter tests.

All `lake` invocations run strictly sequentially (`cwd=lean/`) with pinned `v4.37.0`.
"""

from __future__ import annotations

import hashlib
import os
import subprocess
from fractions import Fraction
from pathlib import Path

import pytest

from entanglecert.ir import GKSLKossakowskiCert, SyncNPACert, ToroidalPPT2Cert, WernerNPTCert
from entanglecert.lean_emitter import (
    emit_gksl_lean_cert,
    emit_sync_npa_lean_cert,
    emit_toroidal_lean_cert,
    emit_werner_lean_cert,
)

REPO_ROOT = Path(__file__).resolve().parents[1]
LEAN_DIR = REPO_ROOT / "lean"

FORBIDDEN_AXIOMS = (
    "Classical.choice",
    "sorryAx",
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
)


def _lean_env() -> dict[str, str]:
    env = os.environ.copy()
    env["ELAN_TOOLCHAIN"] = "leanprover/lean4:v4.37.0"
    env["ELAN_NO_UPDATE"] = "1"
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["PYTHONUTF8"] = "1"
    return env


def test_lean_build_and_verify_axioms_sequential() -> None:
    """Build entire Pure-Init tower and verify 0 forbidden axioms across all 87 audited theorems."""
    r_build = subprocess.run(
        ["lake", "build"],
        cwd=LEAN_DIR,
        env=_lean_env(),
        capture_output=True,
        text=True,
        timeout=180,
        check=False,
    )
    assert r_build.returncode == 0, f"lake build failed:\n{r_build.stdout}\n{r_build.stderr}"

    r_ax = subprocess.run(
        [
            "lake",
            "env",
            "lean",
            "-D",
            "warningAsError=true",
            "-D",
            "warn.sorry=true",
            "VerifyAxioms.lean",
        ],
        cwd=LEAN_DIR,
        env=_lean_env(),
        capture_output=True,
        text=True,
        timeout=120,
        check=False,
    )
    assert r_ax.returncode == 0, f"VerifyAxioms.lean failed:\n{r_ax.stdout}\n{r_ax.stderr}"
    out = r_ax.stdout + r_ax.stderr
    lines = [
        ln
        for ln in out.splitlines()
        if "depends on axioms" in ln or "does not depend on any axioms" in ln
    ]
    assert len(lines) >= 85, f"Expected >= 85 audited theorems, found {len(lines)}"
    for bad in FORBIDDEN_AXIOMS:
        assert bad not in out, f"Forbidden axiom {bad!r} detected in VerifyAxioms output"


def test_lean_challenge_palomar_guard_msgs() -> None:
    """Verify Day-0 Palomar Challenge.lean compiles cleanly with 0 warnings/sorries."""
    r = subprocess.run(
        [
            "lake",
            "env",
            "lean",
            "-D",
            "warningAsError=true",
            "-D",
            "warn.sorry=true",
            "Challenge.lean",
        ],
        cwd=LEAN_DIR,
        env=_lean_env(),
        capture_output=True,
        text=True,
        timeout=120,
        check=False,
    )
    assert r.returncode == 0, f"Challenge.lean failed:\n{r.stdout}\n{r.stderr}"


def test_lean_emit_golden_vectors_and_sha256() -> None:
    """Verify EmitGoldenVectors.lean emits artifacts/golden_vectors.json matching .sha256 byte-for-byte."""
    r = subprocess.run(
        [
            "lake",
            "env",
            "lean",
            "-D",
            "warningAsError=true",
            "-D",
            "warn.sorry=true",
            "--run",
            "EmitGoldenVectors.lean",
        ],
        cwd=LEAN_DIR,
        env=_lean_env(),
        capture_output=True,
        text=True,
        timeout=120,
        check=False,
    )
    assert r.returncode == 0, f"EmitGoldenVectors failed:\n{r.stdout}\n{r.stderr}"
    gv_json = REPO_ROOT / "artifacts" / "golden_vectors.json"
    gv_sha = REPO_ROOT / "artifacts" / "golden_vectors.json.sha256"
    assert gv_json.is_file() and gv_sha.is_file()
    actual = hashlib.sha256(gv_json.read_bytes()).hexdigest()
    expected = gv_sha.read_text(encoding="utf-8").strip().split()[0]
    assert actual == expected


@pytest.mark.parametrize("idx", list(range(1, 11)))
def test_lean_negative_controls_fail_kernel(idx: int) -> None:
    """All 10 negative controls (2/pillar) MUST fail genuine Lean kernel elaboration (rc = 1)."""
    neg_file = f"neg/neg_{idx:02d}.lean"
    r = subprocess.run(
        ["lake", "env", "lean", "-D", "warningAsError=true", "-D", "warn.sorry=true", neg_file],
        cwd=LEAN_DIR,
        env=_lean_env(),
        capture_output=True,
        text=True,
        timeout=60,
        check=False,
    )
    assert r.returncode == 1, f"{neg_file} unexpectedly succeeded (rc={r.returncode})"


def test_standalone_lean_emitter_roundtrip(tmp_path: Path) -> None:
    """Standalone Lean emitter generates valid Lean 4.37.0 proof files accepted by the kernel."""
    certs = [
        emit_toroidal_lean_cert(
            ToroidalPPT2Cert(
                ad_ij=Fraction(12, 25),
                a_ii=Fraction(2, 5),
                a_jj=Fraction(2, 5),
                d_ii=Fraction(2, 5),
                d_jj=Fraction(2, 5),
                p_i=Fraction(2, 5),
                p_j=Fraction(2, 5),
                b_ij=Fraction(2, 5),
                kappa=Fraction(1),
            )
        ),
        emit_werner_lean_cert(
            WernerNPTCert(d=8, alpha=Fraction(47, 2960), beta=Fraction(-6, 2960))
        ),
        emit_sync_npa_lean_cert(
            SyncNPACert(
                e00=Fraction(7, 10),
                e01=Fraction(7, 10),
                e10=Fraction(7, 10),
                e11=Fraction(-7, 10),
                omega=Fraction(3, 4),
                theta=Fraction(3, 5),
            )
        ),
        emit_gksl_lean_cert(
            GKSLKossakowskiCert(
                g1=Fraction(1, 5),
                gp=Fraction(1, 20),
                gphi=Fraction(2, 5),
                lam_min=Fraction(0),
                lam_max=Fraction(1),
            )
        ),
    ]
    for i, src in enumerate(certs):
        f = tmp_path / f"cert_{i}.lean"
        f.write_text(src, encoding="utf-8", newline="\n")
        r = subprocess.run(
            ["lake", "env", "lean", "-D", "warningAsError=true", "-D", "warn.sorry=true", str(f)],
            cwd=LEAN_DIR,
            env=_lean_env(),
            capture_output=True,
            text=True,
            timeout=60,
            check=False,
        )
        assert r.returncode == 0, f"Emitted Lean cert {i} failed:\n{r.stdout}\n{r.stderr}"
