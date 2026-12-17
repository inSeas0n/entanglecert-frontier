"""Law 5A1 drop-in QuTiP/NumPy/Clarabel shim tests and strictly read-only Channel-1
`mirage.py::_probe_psd_ppt` anchor audit tests (including Linux CI synthetic fallback).
"""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path

import numpy as np

from entanglecert.cli import main as cli_main
from entanglecert.local_anchor_audit import run_channel1_mirage_audit
from entanglecert.shim import (
    certify_choi_or_density,
    certify_kossakowski,
    guard_clarabel_solution,
)


class _MockQobj:
    """Minimal QuTiP-compatible wrapper exposing `.full()`."""

    def __init__(self, arr: np.ndarray) -> None:
        self._arr = arr

    def full(self) -> np.ndarray:
        return self._arr


def test_law_5a1_dropin_qutip_numpy_shim() -> None:
    """Drop-in shim certifies exact PSD/PPT/Kossakowski matrices and rejects non-physical ones."""
    # Valid 2-qubit maximally mixed state via QuTiP-like `.full()`
    rho_mm = _MockQobj(0.25 * np.eye(4, dtype=np.float64))
    r_ok = certify_choi_or_density(
        rho_mm, d_a=2, d_b=2, expected_trace=Fraction(1), require_ppt=True
    )
    assert r_ok.valid

    # Valid complex Hermitian qubit Kossakowski matrix (g1=1/5, gp=1/20, gphi=2/5)
    K_valid = np.array(
        [
            [0.125 + 0.0j, 0.0 + 0.075j, 0.0 + 0.0j],
            [0.0 - 0.075j, 0.125 + 0.0j, 0.0 + 0.0j],
            [0.0 + 0.0j, 0.0 + 0.0j, 0.4 + 0.0j],
        ],
        dtype=np.complex128,
    )
    rk_ok = certify_kossakowski(_MockQobj(K_valid), max_den=1000)
    assert rk_ok.valid

    # Non-physical complex Hermitian Kossakowski (gp = -1/100) rejected fail-closed
    K_bad = np.array(
        [
            [0.095 + 0.0j, 0.0 + 0.105j, 0.0 + 0.0j],
            [0.0 - 0.105j, 0.095 + 0.0j, 0.0 + 0.0j],
            [0.0 + 0.0j, 0.0 + 0.0j, 0.4 + 0.0j],
        ],
        dtype=np.complex128,
    )
    rk_bad = certify_kossakowski(K_bad, max_den=1000)
    assert not rk_bad.valid

    # Clarabel status guard rejects ALMOST_OPTIMAL & NEARLY_FEASIBLE
    assert not guard_clarabel_solution("ALMOST_OPTIMAL").valid
    assert not guard_clarabel_solution("NEARLY_FEASIBLE").valid
    assert guard_clarabel_solution("Solved").valid


def test_channel1_mirage_readonly_audit_and_ci_fallback(tmp_path: Path) -> None:
    """Channel-1 audit catches both -1e-10 boundary cliffs with 0 false passes and 0 external writes."""
    live_res = run_channel1_mirage_audit()
    assert live_res["readonly_integrity_verified"] is True
    assert live_res["entanglecert_exact_q_false_passes"] == 0
    assert live_res["mirage_float64_false_passes"] == 2
    assert live_res["boundary_cliffs_caught"] == 2

    # Explicitly test graceful synthetic CI fallback when anchor file does not exist
    syn_res = run_channel1_mirage_audit(anchor_path=tmp_path / "nonexistent_mirage.py")
    assert syn_res["mode"] == "synthetic_ci_parity"
    assert syn_res["readonly_integrity_verified"] is True
    assert syn_res["entanglecert_exact_q_false_passes"] == 0
    assert syn_res["mirage_float64_false_passes"] == 2
    assert syn_res["boundary_cliffs_caught"] == 2


def test_cli_entrypoints() -> None:
    """Smoke-test entanglecert CLI subcommands."""
    assert cli_main(["info"]) == 0
    assert (
        cli_main(
            [
                "verify-golden",
                "--path",
                str(Path(__file__).resolve().parents[1] / "artifacts" / "golden_vectors.json"),
            ]
        )
        == 0
    )
    assert cli_main(["audit-mirage"]) == 0
    assert cli_main(["emit-werner-lean", "--dim", "8"]) == 0
