"""Z3 symbolic verification suite, 100% 3-way bit-exact parity (Lean <-> Python <-> Oracle),
and Clarabel float64 discovery -> exact-Q rationalization certification tests.
"""

from __future__ import annotations

import importlib.util
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np

from entanglecert.discovery import (
    discover_kossakowski_projection,
    discover_npa_chsh_gram,
    discover_ppt_cost_step,
    discover_two_extension_3qubit,
)
from entanglecert.extend_cost import isotropic_remark1_extension
from entanglecert.nonmarkov_gksl import qubit_kossakowski_matrices
from entanglecert.rat_ldlt import QMatrix
from entanglecert.verify import verify_golden_vectors_file

REPO_ROOT = Path(__file__).resolve().parents[1]


def test_z3_symbolic_suite_all_pass() -> None:
    """All >= 30 independent Z3 QF_LRA/QF_NIA/QF_NRA checks must pass with zero `unknown`."""
    script_path = REPO_ROOT / "proofs" / "symbolic" / "verify_entangle_z3.py"
    spec = importlib.util.spec_from_file_location("verify_entangle_z3", script_path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    results = mod.run_all_z3_checks()
    assert len(results) >= 30
    failed = [r for r in results if not r.passed]
    assert not failed, f"Failed Z3 checks: {failed}"


def test_three_way_bit_exact_golden_vector_parity() -> None:
    """Enforce 100% 3-way bit-exact parity across all 44 golden vectors."""
    res = verify_golden_vectors_file(REPO_ROOT / "artifacts" / "golden_vectors.json")
    assert res["ok"], f"3-way parity failure: {res}"
    assert res["vector_count"] >= 40
    assert res["matched_3way"] == res["vector_count"]


def test_clarabel_discovery_to_exact_q_certification() -> None:
    """Clarabel float64 discovery feeds exact-Q rationalization and LDL^T verification cleanly."""
    # EN4a: Rational quantum CHSH witness certifies PSD; PR box fails fail-closed
    q_npa = discover_npa_chsh_gram(
        Fraction(7, 10), Fraction(7, 10), Fraction(7, 10), Fraction(-7, 10)
    )
    assert q_npa.certified and q_npa.receipt.valid
    pr_npa = discover_npa_chsh_gram(Fraction(1), Fraction(1), Fraction(1), Fraction(-1))
    assert not pr_npa.certified and not pr_npa.receipt.valid

    # EN3b: Isotropic F=5/8 2-extension certifies; Bell state F=1 rejected
    rho_iso, _ = isotropic_remark1_extension()
    ext_ok = discover_two_extension_3qubit(rho_iso)
    assert ext_ok.certified and ext_ok.receipt.valid

    z = Fraction(0)
    bell_rho: QMatrix = [
        [Fraction(1, 2), z, z, Fraction(1, 2)],
        [z, z, z, z],
        [z, z, z, z],
        [Fraction(1, 2), z, z, Fraction(1, 2)],
    ]
    ext_bad = discover_two_extension_3qubit(bell_rho)
    assert not ext_bad.certified

    # EN3a: Two-qutrit 9x9 Werner PPT cost step discovery certifies exact-Q PSD
    rho_qutrit: QMatrix = [[z] * 9 for _ in range(9)]
    for a in range(3):
        for b in range(3):
            rho_qutrit[a * 3 + b][a * 3 + b] += Fraction(2, 15)
            rho_qutrit[a * 3 + b][b * 3 + a] += Fraction(-1, 15)
    ppt_step = discover_ppt_cost_step(rho_qutrit, 3, 3)
    assert ppt_step.certified and ppt_step.receipt.valid

    # EN5b: Non-physical noisy qubit Kossakowski (gp=-1/100) repaired via Clarabel projection
    K_re_q, K_im_q = qubit_kossakowski_matrices(Fraction(1, 5), Fraction(-1, 100), Fraction(2, 5))
    K_re_f = np.array([[float(x) for x in row] for row in K_re_q], dtype=np.float64)
    K_im_f = np.array([[float(x) for x in row] for row in K_im_q], dtype=np.float64)
    proj = discover_kossakowski_projection(K_re_f, K_im_f)
    assert proj.certified and proj.receipt.valid
