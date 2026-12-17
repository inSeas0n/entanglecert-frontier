"""Adversarial Red-Team Suite (`ATK-01`..`ATK-12`): 12/12 blocked fail-closed (0 FN / 0 FP)."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path

import numpy as np

from entanglecert.extend_cost import (
    isotropic_remark1_extension,
    verify_extend_cost_scalar,
    verify_two_extension_3qubit,
)
from entanglecert.ir import SchemaValidationError, check_safe_int_cliff, verify_receipt_envelope
from entanglecert.nonmarkov_gksl import verify_nonmarkov_witness_2mode, verify_qubit_kossakowski
from entanglecert.npt_bound_ent import verify_two_qubit_ppt, verify_werner_npt
from entanglecert.shim import certify_choi_or_density, certify_kossakowski, guard_clarabel_solution
from entanglecert.sync_npa import verify_sync_npa
from entanglecert.toroidal_ppt2 import verify_toroidal_ppt2_pair
from entanglecert.verify import verify_golden_vectors_file, verify_pipeline_dict

REPO_ROOT = Path(__file__).resolve().parents[1]


def test_atk01_bug1a_universal_m2_blocked() -> None:
    r = verify_toroidal_ppt2_pair("12/25", "2/5", "2/5", "2/5", "2/5", "2/5", "2/5", "2/5", 2)
    assert not r.valid
    assert "toroidal_mixing_insufficient" in r.reason
    assert r.outputs["toroidal_residual"] == "-4/25"


def test_atk02_bug1b_overcoherent_choi_blocked() -> None:
    r = verify_toroidal_ppt2_pair("12/25", "2/5", "2/5", "2/5", "2/5", "2/5", "2/5", "3/5", 1)
    assert not r.valid
    assert "doc_choi_ppt_psd_violated" in r.reason


def test_atk03_bug2a_separable_or_dim2_werner_blocked() -> None:
    r_sep = verify_werner_npt(8, "47/3056", "6/3056")
    r_d2 = verify_werner_npt(2, "1/2", "-1/2")
    assert not r_sep.valid and "werner_not_npt_or_dim2_impossible" in r_sep.reason
    assert not r_d2.valid and "werner_not_npt_or_dim2_impossible" in r_d2.reason


def test_atk04_bug2b_npt_isotropic_2qubit_blocked() -> None:
    r = verify_two_qubit_ppt("3/8", "1/8", "1/8", "3/8", "1/4")
    assert not r.valid
    assert "two_qubit_ppt_det_violated" in r.reason
    assert r.outputs["bell_fidelity"] == "5/8"


def test_atk05_bug3a_nonmonotone_ppt_cost_blocked() -> None:
    r = verify_extend_cost_scalar("1", "10/9", "1/2")
    assert not r.valid
    assert "ppt_cost_chain_not_psd_or_gap_nonzero" in r.reason


def test_atk06_bug3b_bell_state_or_asymmetric_2ext_blocked() -> None:
    r_bell = verify_extend_cost_scalar("1", "1", "1")
    assert not r_bell.valid
    assert "two_ext_monogamy_or_swap_violated" in r_bell.reason

    # Break B<->E swap symmetry on Remark 1 extension
    rho_iso, omega_iso = isotropic_remark1_extension()
    omega_asym = [list(row) for row in omega_iso]
    omega_asym[1][1] += Fraction(1, 32)
    omega_asym[2][2] -= Fraction(1, 32)
    r_asym = verify_two_extension_3qubit(rho_iso, omega_asym)
    assert not r_asym.valid
    assert "two_ext_monogamy_or_swap_violated" in r_asym.reason


def test_atk07_bug4a_pr_box_blocked() -> None:
    r = verify_sync_npa(1, 1, 1, -1, "3/4", "1/2")
    assert not r.valid
    assert "npa_tsirelson_sos_refuted" in r.reason
    assert r.outputs["chsh_sos_gap"] == "-4"


def test_atk08_bug4b_invalid_threshold_mixing_blocked() -> None:
    r = verify_sync_npa("7/10", "7/10", "7/10", "-7/10", 2, "1/4")
    assert not r.valid
    assert "threshold_mix_prob_invalid" in r.reason


def test_atk09_bug5a_unnormalized_or_negative_markov_witness_blocked() -> None:
    r_unnorm = verify_nonmarkov_witness_2mode("-1/2", "1/2", 2, 0, 0, 1)
    r_negm = verify_nonmarkov_witness_2mode("-1/2", "1/2", 1, 0, 0, 1, cm0="-1/4", cm1="0")
    assert not r_unnorm.valid and "nonmarkov_witness_unnormalized_or_unsound" in r_unnorm.reason
    assert not r_negm.valid and "nonmarkov_witness_unnormalized_or_unsound" in r_negm.reason


def test_atk10_bug5b_negative_gp_kossakowski_blocked() -> None:
    r = verify_qubit_kossakowski("1/5", "-1/100", "2/5")
    assert not r.valid
    assert "kossakowski_not_psd" in r.reason
    assert r.outputs["kossakowski_quad"] == "-1/50"


def test_atk11_nonhermitian_float_mirage_nan_almost_optimal_blocked() -> None:
    @dataclass
    class _AlmostSol:
        status: str
        x: list[float]

    assert not certify_choi_or_density(np.array([[0.5, 0.3], [0.1, 0.5]])).valid
    assert not certify_kossakowski(np.array([[-1e-10, 0.0], [0.0, 1.0]])).valid
    assert not certify_choi_or_density(np.array([[float("nan"), 0.0], [0.0, 1.0]])).valid
    assert not certify_choi_or_density(np.array([[float("inf"), 0.0], [0.0, 1.0]])).valid
    assert not guard_clarabel_solution(_AlmostSol(status="ALMOST_OPTIMAL", x=[0.0])).valid
    assert not guard_clarabel_solution(_AlmostSol(status="NEARLY_FEASIBLE", x=[0.0])).valid


def test_atk12_tampered_sha256_unknown_schema_and_int_cliff_blocked(tmp_path: Path) -> None:
    # 1-bit mutation in golden_vectors.json detected via .sha256
    src_json = (REPO_ROOT / "artifacts" / "golden_vectors.json").read_bytes()
    src_sha = (REPO_ROOT / "artifacts" / "golden_vectors.json.sha256").read_text(encoding="utf-8")
    mutated = bytearray(src_json)
    mutated[0] ^= 0x01
    bad_json = tmp_path / "golden_vectors.json"
    bad_sha = tmp_path / "golden_vectors.json.sha256"
    bad_json.write_bytes(bytes(mutated))
    bad_sha.write_text(src_sha, encoding="utf-8")
    res = verify_golden_vectors_file(bad_json, bad_sha)
    assert not res["ok"]
    assert "sha256_or_strict_schema_breach" in res["reason"]

    # Tampered receipt envelope
    r = verify_werner_npt(8, "47/2960", "-6/2960").to_dict()
    r["reason"] = "tampered"
    ok_env, _ = verify_receipt_envelope(r)
    assert not ok_env

    # Unknown schema key
    bad_pipe = verify_pipeline_dict({"rogue_key": "injected"})
    assert not bad_pipe.valid
    assert "sha256_or_strict_schema_breach" in bad_pipe.reason

    # 2^53 safe integer cliff
    try:
        check_safe_int_cliff(1 << 53)
        raise AssertionError("Expected SchemaValidationError on 2^53 cliff")
    except SchemaValidationError:
        pass


def test_zero_false_positives_on_valid_witnesses() -> None:
    """Positive controls across all 5 pillars pass with 0 false positives."""
    assert verify_toroidal_ppt2_pair(
        "12/25", "2/5", "2/5", "2/5", "2/5", "2/5", "2/5", "2/5", 1
    ).valid
    assert verify_werner_npt(3, "1579/12582", "-543/12582").valid
    assert verify_werner_npt(8, "47/2960", "-6/2960").valid
    assert verify_two_qubit_ppt("1/4", "1/4", "1/4", "1/4", "1/4").valid
    assert verify_extend_cost_scalar("1", "1", "5/8").valid
    assert verify_sync_npa("7/10", "7/10", "7/10", "-7/10", "3/4", "3/5").valid
    assert verify_nonmarkov_witness_2mode("-1/2", "1/2", 1, 0, 0, 1).valid
    assert verify_qubit_kossakowski("1/5", "1/20", "2/5").valid
