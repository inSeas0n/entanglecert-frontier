"""Pillar EN5: Non-Markovianity Witness Lower Bounds & GKSL Kossakowski Physicality
(arXiv:2609.36080, arXiv:2612.00808, arXiv:2609.09033).

Zero-float exact-Q verification of:
- EN5a: Cleared-denominator witness normalization, trace cancellation, geometric D_T and
        positive-POVM RHP lower bounds.
- EN5b: Exact realified Hermitian LDL^T certification of arbitrary Kossakowski matrices
        and exact single-qubit GKSL SOS physicality near the non-heating boundary.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Any

from entanglecert.ir import CertReceipt, frac_to_str, parse_exact_rat
from entanglecert.rat_ldlt import QMatrix, verify_hermitian_psd_q


def qubit_kossakowski_matrices(
    g1: Fraction, gp: Fraction, gphi: Fraction
) -> tuple[QMatrix, QMatrix]:
    """Exact 3x3 Hermitian Kossakowski matrix `K = K_re + i K_im` in the Pauli basis.

    `K_re = diag((g1+gp)/2, (g1+gp)/2, gphi)`, `K_im[0,1] = -(g1-gp)/2`, `K_im[1,0] = +(g1-gp)/2`.
    Matches `z^* K z = (g1+gp)/2*(x1^2+y1^2+x2^2+y2^2) + (g1-gp)*(y1*x2 - x1*y2) + gphi*(x3^2+y3^2)`.
    """
    z = Fraction(0)
    a = (g1 + gp) * Fraction(1, 2)
    b = (g1 - gp) * Fraction(1, 2)
    K_re: QMatrix = [
        [a, z, z],
        [z, a, z],
        [z, z, gphi],
    ]
    K_im: QMatrix = [
        [z, b, z],
        [-b, z, z],
        [z, z, z],
    ]
    return K_re, K_im


def verify_nonmarkov_witness_2mode(
    c0: Any,
    c1: Any,
    w0: Any,
    w1: Any,
    lam_min: Any,
    lam_max: Any,
    *,
    cm0: Any = 0,
    cm1: Any = 0,
) -> CertReceipt:
    """Bit-exact mirror of Lean `GoldenVectors.mkEN5a` + Markovian positivity guard."""
    qc0 = parse_exact_rat(c0, field_name="c0")
    qc1 = parse_exact_rat(c1, field_name="c1")
    qw0 = parse_exact_rat(w0, field_name="w0")
    qw1 = parse_exact_rat(w1, field_name="w1")
    qlmin = parse_exact_rat(lam_min, field_name="lam_min")
    qlmax = parse_exact_rat(lam_max, field_name="lam_max")
    qcm0 = parse_exact_rat(cm0, field_name="cm0")
    qcm1 = parse_exact_rat(cm1, field_name="cm1")

    lhs = Fraction(-2) * (qc0 * qw0 + qc1 * qw1)
    span = qlmax - qlmin
    geo_rhs = span * (abs(qc0) + abs(qc1))
    rhp_rhs = (abs(qc0) + abs(qc1)) - (qc0 + qc1)
    markov_eval = qcm0 * qw0 + qcm1 * qw1

    valid = True
    reason = "ok"
    if qlmin > qlmax or qw0 < qlmin or qw0 > qlmax or qw1 < qlmin or qw1 > qlmax:
        valid = False
        reason = (
            f"nonmarkov_witness_unnormalized_or_unsound: w=({qw0},{qw1}) outside [{qlmin},{qlmax}]"
        )
    elif markov_eval < 0:
        valid = False
        reason = f"nonmarkov_witness_unnormalized_or_unsound: Tr(C^M W)={markov_eval} < 0"

    return CertReceipt(
        schema="entanglecert-receipt-v1",
        pillar="EN5a",
        valid=valid,
        reason=reason,
        inputs={
            "c0": frac_to_str(qc0),
            "c1": frac_to_str(qc1),
            "w0": frac_to_str(qw0),
            "w1": frac_to_str(qw1),
            "lam_min": frac_to_str(qlmin),
            "lam_max": frac_to_str(qlmax),
        },
        outputs={
            "witness_lhs": frac_to_str(lhs),
            "span": frac_to_str(span),
            "geo_rhs": frac_to_str(geo_rhs),
            "rhp_rhs": frac_to_str(rhp_rhs),
        },
        witness={
            "geo_bound_holds": lhs <= geo_rhs,
            "markov_eval": frac_to_str(markov_eval),
        },
    ).with_digest()


def verify_qubit_kossakowski(
    g1: Any,
    gp: Any,
    gphi: Any,
    lam_min: Any = 0,
    lam_max: Any = 1,
    x1: Any = 1,
    y1: Any = 0,
    x2: Any = 0,
    y2: Any = 1,
    x3: Any = 0,
    y3: Any = 0,
) -> CertReceipt:
    """Bit-exact mirror of Lean `NonMarkovGKSL.verifyNonMarkovGKSL` + realified `LDL^T` audit."""
    qg1 = parse_exact_rat(g1, field_name="g1")
    qgp = parse_exact_rat(gp, field_name="gp")
    qgphi = parse_exact_rat(gphi, field_name="gphi")
    qlmin = parse_exact_rat(lam_min, field_name="lam_min")
    qlmax = parse_exact_rat(lam_max, field_name="lam_max")
    qx1 = parse_exact_rat(x1, field_name="x1")
    qy1 = parse_exact_rat(y1, field_name="y1")
    qx2 = parse_exact_rat(x2, field_name="x2")
    qy2 = parse_exact_rat(y2, field_name="y2")
    qx3 = parse_exact_rat(x3, field_name="x3")
    qy3 = parse_exact_rat(y3, field_name="y3")

    k_quad = (
        ((qg1 + qgp) * Fraction(1, 2)) * (qx1 * qx1 + qy1 * qy1 + qx2 * qx2 + qy2 * qy2)
        + (qg1 - qgp) * (qy1 * qx2 - qx1 * qy2)
        + qgphi * (qx3 * qx3 + qy3 * qy3)
    )
    k_sos = (
        (qg1 * Fraction(1, 2)) * ((qx1 - qy2) ** 2 + (qy1 + qx2) ** 2)
        + (qgp * Fraction(1, 2)) * ((qx1 + qy2) ** 2 + (qy1 - qx2) ** 2)
        + qgphi * (qx3 * qx3 + qy3 * qy3)
    )
    assert k_quad == k_sos

    K_re, K_im = qubit_kossakowski_matrices(qg1, qgp, qgphi)
    ldlt = verify_hermitian_psd_q(K_re, K_im)

    valid = qg1 >= 0 and qgp >= 0 and qgphi >= 0 and qlmin <= qlmax and ldlt.is_psd
    if valid:
        reason = "ok"
    elif qlmin > qlmax:
        reason = f"nonmarkov_witness_unnormalized_or_unsound: lam_min={qlmin} > lam_max={qlmax}"
    else:
        reason = (
            f"kossakowski_not_psd: g1={qg1}, gp={qgp}, gphi={qgphi}, "
            f"kossakowski_quad={k_quad}, ldlt={ldlt.reason}"
        )

    return CertReceipt(
        schema="entanglecert-receipt-v1",
        pillar="EN5b",
        valid=valid,
        reason=reason,
        inputs={
            "g1": frac_to_str(qg1),
            "gp": frac_to_str(qgp),
            "gphi": frac_to_str(qgphi),
            "lam_min": frac_to_str(qlmin),
            "lam_max": frac_to_str(qlmax),
            "x1": frac_to_str(qx1),
            "y1": frac_to_str(qy1),
            "x2": frac_to_str(qx2),
            "y2": frac_to_str(qy2),
            "x3": frac_to_str(qx3),
            "y3": frac_to_str(qy3),
        },
        outputs={
            "kossakowski_quad": frac_to_str(k_quad),
            "kossakowski_sos": frac_to_str(k_sos),
        },
        witness={
            "realified_ldlt_psd": ldlt.is_psd,
            "pivots": [frac_to_str(p) for p in ldlt.pivots],
            "counterexample_quad": (
                frac_to_str(ldlt.counterexample_quad)
                if ldlt.counterexample_quad is not None
                else "none"
            ),
        },
    ).with_digest()


def verify_kossakowski_matrix(K_re: QMatrix, K_im: QMatrix | None = None) -> CertReceipt:
    """Certify an arbitrary `m x m` complex Hermitian GKSL Kossakowski matrix via realified `LDL^T`."""
    verdict = verify_hermitian_psd_q(K_re, K_im)
    return CertReceipt(
        schema="entanglecert-receipt-v1",
        pillar="EN5b",
        valid=verdict.is_psd,
        reason="ok" if verdict.is_psd else f"kossakowski_not_psd: {verdict.reason}",
        inputs={"dim": str(len(K_re))},
        outputs={
            "is_psd": str(verdict.is_psd).lower(),
            "is_strict_pd": str(verdict.is_strict_pd).lower(),
            "min_pivot": frac_to_str(min(verdict.pivots)) if verdict.pivots else "none",
        },
        witness={
            "pivots": [frac_to_str(p) for p in verdict.pivots],
            "counterexample_quad": (
                frac_to_str(verdict.counterexample_quad)
                if verdict.counterexample_quad is not None
                else "none"
            ),
        },
    ).with_digest()
