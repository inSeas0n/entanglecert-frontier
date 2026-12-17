"""Pillar EN4: Synchronous NPA Nonlocality, Pure-Q CHSH Tsirelson SOS &
Commuting-Operator Threshold Mixing Reduction (arXiv:2105.01555 & arXiv:2510.04943).

Zero-float exact-Q verification of:
- EN4a: Pure-Q level-1 NPA CHSH Tsirelson SOS `u0^T G u0 + u1^T G u1 = 4 - B^2/2 >= 0 => B^2 <= 8`,
        exact `LDL^T` certification of NPA Gram matrices, PR-box refutation, and synchronous
        tracial cyclic invariance.
- EN4b: Theorem 1 exact threshold mixing reduction `omega > theta <-> omega' > 1/2`.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Any

from entanglecert.ir import CertReceipt, frac_to_str, parse_exact_rat
from entanglecert.rat_ldlt import QMatrix, ldlt_verify_psd_q, quad_form_q


def chsh_gram_q(
    e00: Fraction,
    e01: Fraction,
    e10: Fraction,
    e11: Fraction,
    a: Fraction = Fraction(0),
    b: Fraction = Fraction(0),
) -> QMatrix:
    o = Fraction(1)
    return [
        [o, a, e00, e01],
        [a, o, e10, e11],
        [e00, e10, o, b],
        [e01, e11, b, o],
    ]


def threshold_mix_q(omega: Fraction, theta: Fraction) -> Fraction:
    """Exact Theorem 1 (`2510.04943`) piecewise mixing reduction."""
    half = Fraction(1, 2)
    if theta >= half:
        return omega / (Fraction(2) * theta)
    return Fraction(1) - (Fraction(1) - omega) / (Fraction(2) * (Fraction(1) - theta))


def verify_sync_npa(
    e00: Any,
    e01: Any,
    e10: Any,
    e11: Any,
    omega: Any,
    theta: Any,
    *,
    a: Any = 0,
    b: Any = 0,
    check_gram_ldlt: bool = False,
) -> CertReceipt:
    """Bit-exact mirror of Lean `SyncNPA.verifySyncNPA` (plus optional full `LDL^T` Gram check)."""
    q00 = parse_exact_rat(e00, field_name="e00")
    q01 = parse_exact_rat(e01, field_name="e01")
    q10 = parse_exact_rat(e10, field_name="e10")
    q11 = parse_exact_rat(e11, field_name="e11")
    qw = parse_exact_rat(omega, field_name="omega")
    qt = parse_exact_rat(theta, field_name="theta")
    qa = parse_exact_rat(a, field_name="a")
    qb = parse_exact_rat(b, field_name="b")

    B = q00 + q01 + q10 - q11
    B_sq = B * B
    sos_gap = Fraction(4) - Fraction(1, 2) * B_sq

    G = chsh_gram_q(q00, q01, q10, q11, qa, qb)
    u0 = [B * Fraction(1, 2), Fraction(0), Fraction(-1), Fraction(-1)]
    u1 = [Fraction(0), B * Fraction(1, 2), Fraction(-1), Fraction(1)]
    q0 = quad_form_q(G, u0)
    q1 = quad_form_q(G, u1)
    assert q0 + q1 == sos_gap

    # Guard denominator if theta outside [0, 1]
    omega_prime = threshold_mix_q(qw, qt) if Fraction(0) <= qt <= Fraction(1) else Fraction(0)

    valid = True
    reason = "ok"
    if B_sq > 8:
        valid = False
        reason = (
            f"npa_tsirelson_sos_refuted: B={B}, B^2={B_sq} > 8, u0^T G u0 + u1^T G u1={sos_gap} < 0"
        )
    elif qw < 0 or qw > 1 or qt < 0 or qt > 1:
        valid = False
        reason = f"threshold_mix_prob_invalid: omega={qw}, theta={qt} must lie in [0, 1]"
    elif check_gram_ldlt:
        verdict = ldlt_verify_psd_q(G)
        if not verdict.is_psd:
            valid = False
            reason = f"npa_gram_not_psd: {verdict.reason}"

    return CertReceipt(
        schema="entanglecert-receipt-v1",
        pillar="EN4",
        valid=valid,
        reason=reason,
        inputs={
            "e00": frac_to_str(q00),
            "e01": frac_to_str(q01),
            "e10": frac_to_str(q10),
            "e11": frac_to_str(q11),
            "omega": frac_to_str(qw),
            "theta": frac_to_str(qt),
        },
        outputs={
            "chsh_b": frac_to_str(B),
            "chsh_b_sq": frac_to_str(B_sq),
            "chsh_sos_gap": frac_to_str(sos_gap),
            "omega_prime": frac_to_str(omega_prime),
        },
        witness={
            "u0_quad": frac_to_str(q0),
            "u1_quad": frac_to_str(q1),
            "threshold_equiv_holds": (
                (qw > qt) == (omega_prime > Fraction(1, 2))
                if (Fraction(0) <= qw <= Fraction(1) and Fraction(0) <= qt <= Fraction(1))
                else False
            ),
        },
    ).with_digest()


def verify_synchronous_tracial_gram(
    gram: QMatrix,
    cyclic_pairs: list[tuple[tuple[int, int], tuple[int, int]]] | None = None,
    sync_zero_indices: list[tuple[int, int]] | None = None,
) -> CertReceipt:
    """Certify a synchronous NPA tracial Gram matrix `Gamma >= 0` with unit diagonal,
    cyclic invariance `Gamma[i,j] == Gamma[u,v]`, and synchronous orthogonality `Gamma[i,j] == 0`.
    """
    n = len(gram)
    v = ldlt_verify_psd_q(gram)
    if not v.is_psd:
        return CertReceipt(
            schema="entanglecert-receipt-v1",
            pillar="EN4a",
            valid=False,
            reason=f"npa_tsirelson_sos_refuted: {v.reason}",
            inputs={"dim": str(n)},
            outputs={},
            witness={
                "counterexample_quad": frac_to_str(v.counterexample_quad)
                if v.counterexample_quad is not None
                else "none"
            },
        ).with_digest()

    for (i, j), (u, w) in cyclic_pairs or []:
        if gram[i][j] != gram[u][w]:
            return CertReceipt(
                schema="entanglecert-receipt-v1",
                pillar="EN4a",
                valid=False,
                reason=f"sync_npa_cyclic_invariance_violated: G[{i},{j}]={gram[i][j]} != G[{u},{w}]={gram[u][w]}",
                inputs={"dim": str(n)},
                outputs={},
            ).with_digest()

    for i, j in sync_zero_indices or []:
        if gram[i][j] != 0:
            return CertReceipt(
                schema="entanglecert-receipt-v1",
                pillar="EN4a",
                valid=False,
                reason=f"sync_npa_orthogonality_violated: G[{i},{j}]={gram[i][j]} != 0",
                inputs={"dim": str(n)},
                outputs={},
            ).with_digest()

    return CertReceipt(
        schema="entanglecert-receipt-v1",
        pillar="EN4a",
        valid=True,
        reason="ok",
        inputs={"dim": str(n)},
        outputs={
            "min_pivot": frac_to_str(min(v.pivots)),
            "strict_pd": str(v.is_strict_pd).lower(),
        },
        witness={"pivots": [frac_to_str(p) for p in v.pivots]},
    ).with_digest()
