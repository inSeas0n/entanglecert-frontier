"""Pillar EN2: NPT Bound Entanglement in Every Local Dimension d >= 3 &
2-Qubit PPT Bell-Fidelity Ceiling (arXiv:2611.34921).

Zero-float exact-Q verification of:
- EN2a: Werner state `omega = alpha * I + beta * SWAP` trace, PSD, exact NPT equivalence
        `alpha + d * beta < 0 <-> p(omega) > 0`, Theorem 2 witnesses (`d=3, 8, >=128`),
        and Theorem 4 `d=2` impossibility `p_*(2) = 0`.
- EN2b: Constructive zero-sqrt 2-qubit PPT Bell fidelity `c^2 <= p1 * p2 => F(tau, Phi+) <= 1/2`.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Any

from entanglecert.ir import CertReceipt, frac_to_str, parse_exact_rat


def werner_theorem2_witness(d: int) -> tuple[Fraction, Fraction]:
    """Canonical Theorem 2 (arXiv:2611.34921) rational Werner NPT witness for `d >= 3`."""
    if d < 3:
        raise ValueError(f"Theorem 2 requires d >= 3, got d = {d}")
    if d == 3:
        return Fraction(1579, 12582), Fraction(-543, 12582)
    if d == 8:
        return Fraction(47, 2960), Fraction(-6, 2960)
    denom = (d - 1) * d * d - d
    return Fraction(d - 1, denom), Fraction(-1, denom)


def werner_p_star_bound(d: int) -> Fraction:
    """Theorem 4 upper bound `p_*(d) <= (d - 2) / (2d - 1)` for `d >= 2`."""
    if d < 2:
        raise ValueError(f"d must be >= 2, got {d}")
    return Fraction(d - 2, 2 * d - 1)


def verify_werner_npt(d: int, alpha: Any, beta: Any) -> CertReceipt:
    """Bit-exact mirror of Lean `NPTBoundEnt.verifyWernerNPT`."""
    if isinstance(d, bool) or not isinstance(d, int):
        raise TypeError("d must be int")
    a = parse_exact_rat(alpha, field_name="alpha")
    b = parse_exact_rat(beta, field_name="beta")

    tr = a * Fraction(d * d) + b * Fraction(d)
    lam_sym = a + b
    lam_anti = a - b
    pt_phi = a + b * Fraction(d)
    swap_p = -(a * Fraction(d) + b * Fraction(d * d))

    valid = True
    reason = "ok"
    if d < 3:
        valid = False
        reason = f"werner_not_npt_or_dim2_impossible: d={d} < 3 (p_*(2)=0)"
    elif tr != 1:
        valid = False
        reason = f"werner_trace_not_unit: trace={tr}"
    elif lam_sym < 0 or lam_anti < 0:
        valid = False
        reason = f"werner_not_psd: lam_sym={lam_sym}, lam_anti={lam_anti}"
    elif pt_phi >= 0 or swap_p <= 0:
        valid = False
        reason = f"werner_not_npt_or_dim2_impossible: pt_phi_eig={pt_phi}, swap_param={swap_p}"

    return CertReceipt(
        schema="entanglecert-receipt-v1",
        pillar="EN2a",
        valid=valid,
        reason=reason,
        inputs={"d": str(d), "alpha": frac_to_str(a), "beta": frac_to_str(b)},
        outputs={
            "trace": frac_to_str(tr),
            "lam_sym": frac_to_str(lam_sym),
            "lam_anti": frac_to_str(lam_anti),
            "pt_phi_eig": frac_to_str(pt_phi),
            "swap_param": frac_to_str(swap_p),
        },
        witness={
            "p_star_upper": frac_to_str(werner_p_star_bound(d)) if d >= 2 else "n/a",
            "npt_iff_swap_pos_consistent": (pt_phi < 0) == (swap_p > 0) if d > 0 else False,
        },
    ).with_digest()


def verify_two_qubit_ppt(p0: Any, p1: Any, p2: Any, p3: Any, c: Any) -> CertReceipt:
    """Bit-exact mirror of Lean `NPTBoundEnt.verifyTwoQubitPPT`."""
    q0 = parse_exact_rat(p0, field_name="p0")
    q1 = parse_exact_rat(p1, field_name="p1")
    q2 = parse_exact_rat(p2, field_name="p2")
    q3 = parse_exact_rat(p3, field_name="p3")
    qc = parse_exact_rat(c, field_name="c")

    tr = q0 + q1 + q2 + q3
    ppt_det = q1 * q2 - qc * qc
    bell_f = Fraction(1, 2) * (q0 + q3 + Fraction(2) * qc)

    valid = True
    reason = "ok"
    if q0 < 0 or q1 < 0 or q2 < 0 or q3 < 0:
        valid = False
        reason = "two_qubit_negative_diagonal"
    elif tr != 1:
        valid = False
        reason = f"two_qubit_trace_not_unit: trace={tr}"
    elif ppt_det < 0:
        valid = False
        reason = f"two_qubit_ppt_det_violated: c^2={qc * qc} > p1*p2={q1 * q2}, F={bell_f}"

    return CertReceipt(
        schema="entanglecert-receipt-v1",
        pillar="EN2b",
        valid=valid,
        reason=reason,
        inputs={
            "p0": frac_to_str(q0),
            "p1": frac_to_str(q1),
            "p2": frac_to_str(q2),
            "p3": frac_to_str(q3),
            "c": frac_to_str(qc),
        },
        outputs={
            "trace": frac_to_str(tr),
            "ppt_det": frac_to_str(ppt_det),
            "bell_fidelity": frac_to_str(bell_f),
        },
        witness={
            "bell_le_half": bell_f <= Fraction(1, 2),
        },
    ).with_digest()
