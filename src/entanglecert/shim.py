"""Law 5A1 Drop-In QuTiP / NumPy / Clarabel Certification Shim (`entanglecert.shim`).

Single-import drop-in gate that ingests NumPy arrays, QuTiP-like `.full()` operators,
Clarabel solution objects, or exact `Fraction` matrices and returns fail-closed
proof-carrying `CertReceipt` objects with zero floating-point tolerance drift in the TCB.
"""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Any

import numpy as np

from entanglecert.discovery import is_clarabel_status_strictly_solved
from entanglecert.extend_cost import verify_ppt_cost_chain_step, verify_two_extension_3qubit
from entanglecert.ir import CertReceipt, SchemaValidationError, frac_to_str
from entanglecert.nonmarkov_gksl import (
    verify_kossakowski_matrix,
    verify_nonmarkov_witness_2mode,
    verify_qubit_kossakowski,
)
from entanglecert.npt_bound_ent import verify_two_qubit_ppt, verify_werner_npt
from entanglecert.rat_ldlt import (
    QMatrix,
    is_hermitian_q,
    partial_transpose_q,
    rationalize_float_matrix,
    to_q_matrix,
    trace_q,
    verify_hermitian_psd_q,
)
from entanglecert.sync_npa import verify_sync_npa, verify_synchronous_tracial_gram
from entanglecert.toroidal_ppt2 import verify_doc_composition_grid, verify_toroidal_ppt2_pair


def _extract_q_hermitian(obj: Any, *, max_den: int | None = None) -> tuple[QMatrix, QMatrix]:
    """Ingest QuTiP `.full()`, NumPy ndarray, or exact-Q nested lists into `(K_re, K_im)`.

    Never symmetrizes silently — non-Hermitian inputs fail closed.
    """
    if hasattr(obj, "full") and callable(obj.full):
        obj = obj.full()

    if isinstance(obj, np.ndarray):
        if obj.ndim != 2 or obj.shape[0] != obj.shape[1] or obj.shape[0] == 0:
            raise SchemaValidationError(
                f"expected non-empty square 2D array, got shape {obj.shape}"
            )
        re_arr = np.real(obj)
        im_arr = np.imag(obj) if np.iscomplexobj(obj) else np.zeros_like(re_arr, dtype=np.float64)
        if not (np.all(np.isfinite(re_arr)) and np.all(np.isfinite(im_arr))):
            raise SchemaValidationError("hermitian_or_exact_ldlt_or_finite_fail: NaN/Inf rejected")
        if max_den is None:
            K_re = [[Fraction(float(x)) for x in row] for row in re_arr.tolist()]
            K_im = [[Fraction(float(x)) for x in row] for row in im_arr.tolist()]
        else:
            K_re = rationalize_float_matrix(re_arr.tolist(), max_den=max_den, symmetrize=False)
            K_im = rationalize_float_matrix(im_arr.tolist(), max_den=max_den, symmetrize=False)
        return K_re, K_im

    if isinstance(obj, tuple) and len(obj) == 2:
        return to_q_matrix(obj[0]), to_q_matrix(obj[1])

    K_re = to_q_matrix(obj)
    n = len(K_re)
    return K_re, [[Fraction(0)] * n for _ in range(n)]


def guard_clarabel_solution(sol: Any) -> CertReceipt:
    """Reject Clarabel `ALMOST_OPTIMAL`, `NEARLY_FEASIBLE`, `AlmostSolved`, or non-finite primals."""
    status = getattr(sol, "status", sol)
    status_str = str(status)
    if not is_clarabel_status_strictly_solved(status):
        return CertReceipt(
            schema="entanglecert-receipt-v1",
            pillar="DISCOVERY_GUARD",
            valid=False,
            reason=f"hermitian_or_exact_ldlt_or_finite_fail: Clarabel status rejected ({status_str})",
            inputs={"status": status_str},
            outputs={},
        ).with_digest()
    x = getattr(sol, "x", None)
    if x is not None:
        for idx, v in enumerate(x):
            if not math.isfinite(float(v)):
                return CertReceipt(
                    schema="entanglecert-receipt-v1",
                    pillar="DISCOVERY_GUARD",
                    valid=False,
                    reason=f"hermitian_or_exact_ldlt_or_finite_fail: non-finite primal x[{idx}]={v}",
                    inputs={"status": status_str},
                    outputs={},
                ).with_digest()
    return CertReceipt(
        schema="entanglecert-receipt-v1",
        pillar="DISCOVERY_GUARD",
        valid=True,
        reason="ok",
        inputs={"status": status_str},
        outputs={},
    ).with_digest()


def certify_choi_or_density(
    matrix_or_qobj: Any,
    *,
    d_a: int | None = None,
    d_b: int | None = None,
    expected_trace: Fraction | None = None,
    require_ppt: bool = False,
    max_den: int | None = None,
) -> CertReceipt:
    """Drop-in exact-Q PSD (and optional PPT + trace) certifier for NumPy/QuTiP/Fraction matrices."""
    try:
        K_re, K_im = _extract_q_hermitian(matrix_or_qobj, max_den=max_den)
    except SchemaValidationError as exc:
        return CertReceipt(
            schema="entanglecert-receipt-v1",
            pillar="EN2_EN5_SHIM",
            valid=False,
            reason=f"hermitian_or_exact_ldlt_or_finite_fail: {exc}",
            inputs={},
            outputs={},
        ).with_digest()

    if not is_hermitian_q(K_re, K_im):
        return CertReceipt(
            schema="entanglecert-receipt-v1",
            pillar="EN2_EN5_SHIM",
            valid=False,
            reason="hermitian_or_exact_ldlt_or_finite_fail: non-Hermitian matrix rejected",
            inputs={"dim": str(len(K_re))},
            outputs={},
        ).with_digest()

    tr = trace_q(K_re)
    if expected_trace is not None and tr != expected_trace:
        return CertReceipt(
            schema="entanglecert-receipt-v1",
            pillar="EN2_EN5_SHIM",
            valid=False,
            reason=f"hermitian_or_exact_ldlt_or_finite_fail: trace={tr} != expected={expected_trace}",
            inputs={"dim": str(len(K_re))},
            outputs={"trace": frac_to_str(tr)},
        ).with_digest()

    psd_v = verify_hermitian_psd_q(K_re, K_im)
    if not psd_v.is_psd:
        return CertReceipt(
            schema="entanglecert-receipt-v1",
            pillar="EN2_EN5_SHIM",
            valid=False,
            reason=f"hermitian_or_exact_ldlt_or_finite_fail: {psd_v.reason}",
            inputs={"dim": str(len(K_re))},
            outputs={"trace": frac_to_str(tr)},
            witness={
                "counterexample_quad": (
                    frac_to_str(psd_v.counterexample_quad)
                    if psd_v.counterexample_quad is not None
                    else "none"
                )
            },
        ).with_digest()

    if require_ppt:
        if d_a is None or d_b is None or d_a * d_b != len(K_re):
            return CertReceipt(
                schema="entanglecert-receipt-v1",
                pillar="EN2_EN5_SHIM",
                valid=False,
                reason="hermitian_or_exact_ldlt_or_finite_fail: invalid PPT bipartition",
                inputs={"dim": str(len(K_re))},
                outputs={},
            ).with_digest()
        pt_re, pt_im = partial_transpose_q(K_re, K_im, d_a, d_b, subsystem=1)
        pt_v = verify_hermitian_psd_q(pt_re, pt_im)
        if not pt_v.is_psd:
            return CertReceipt(
                schema="entanglecert-receipt-v1",
                pillar="EN2_EN5_SHIM",
                valid=False,
                reason=f"ppt_violated: {pt_v.reason}",
                inputs={"dim": str(len(K_re)), "d_a": str(d_a), "d_b": str(d_b)},
                outputs={"trace": frac_to_str(tr)},
                witness={
                    "counterexample_quad": (
                        frac_to_str(pt_v.counterexample_quad)
                        if pt_v.counterexample_quad is not None
                        else "none"
                    )
                },
            ).with_digest()

    return CertReceipt(
        schema="entanglecert-receipt-v1",
        pillar="EN2_EN5_SHIM",
        valid=True,
        reason="ok",
        inputs={"dim": str(len(K_re)), "require_ppt": str(require_ppt).lower()},
        outputs={"trace": frac_to_str(tr), "min_pivot": frac_to_str(min(psd_v.pivots))},
    ).with_digest()


def certify_kossakowski(matrix_or_qobj: Any, *, max_den: int | None = None) -> CertReceipt:
    """Drop-in GKSL Kossakowski physicality certifier for NumPy/QuTiP/Fraction matrices."""
    try:
        K_re, K_im = _extract_q_hermitian(matrix_or_qobj, max_den=max_den)
    except SchemaValidationError as exc:
        return CertReceipt(
            schema="entanglecert-receipt-v1",
            pillar="EN5b",
            valid=False,
            reason=f"hermitian_or_exact_ldlt_or_finite_fail: {exc}",
            inputs={},
            outputs={},
        ).with_digest()
    return verify_kossakowski_matrix(K_re, K_im)


__all__ = [
    "certify_choi_or_density",
    "certify_kossakowski",
    "guard_clarabel_solution",
    "verify_doc_composition_grid",
    "verify_nonmarkov_witness_2mode",
    "verify_ppt_cost_chain_step",
    "verify_qubit_kossakowski",
    "verify_sync_npa",
    "verify_synchronous_tracial_gram",
    "verify_toroidal_ppt2_pair",
    "verify_two_extension_3qubit",
    "verify_two_qubit_ppt",
    "verify_werner_npt",
]
