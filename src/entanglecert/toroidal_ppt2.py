"""Pillar EN1: Toroidal-Core PPT-Squared DOC Composition Certifier (arXiv:2609.32979).

Zero-float exact-Q verification of:
- EN1a: Exact squared classical mixing `(AD)_ij >= 0` and `(AD)_ij^2 >= 4 * kappa^2 * A_ii * A_jj * D_ii * D_jj`
        forcing nonnegative classical residual `L_ij = (AD)_ij - 2 * kappa * p_i * p_j >= 0`.
- EN1b: Remark 1 `d = 4` rank-1 (`kappa = 1`) vs universal (`m = 2`) separation and
        2x2 DOC Choi/PPT block positivity `B_ij^2 <= A_ii * A_jj`.
- Full `d x d` DOC channel pair `(A, B, C)` and `(D, E, F)` certification.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Any

from entanglecert.ir import CertReceipt, frac_to_str, parse_exact_rat
from entanglecert.rat_ldlt import QMatrix, ldlt_verify_psd_q


def remark1_doc_matrices() -> tuple[QMatrix, QMatrix]:
    """Return Remark 1 Eq. (56)-(58) exact-Q `d = 4` matrices `(A, B)` (`D = A`, `C = E = F = B`)."""
    z = Fraction(0)
    o = Fraction(1)
    q25 = Fraction(2, 5)
    q35 = Fraction(3, 5)
    A: QMatrix = [
        [q25, q35, z, z],
        [q35, q25, z, z],
        [z, z, z, o],
        [z, z, o, z],
    ]
    B: QMatrix = [
        [q25, q25, z, z],
        [q25, q25, z, z],
        [z, z, z, z],
        [z, z, z, z],
    ]
    return A, B


def matmul_q(A: QMatrix, D: QMatrix) -> QMatrix:
    n = len(A)
    return [
        [sum((A[i][k] * D[k][j] for k in range(n)), Fraction(0)) for j in range(n)]
        for i in range(n)
    ]


def verify_toroidal_ppt2_pair(
    ad_ij: Any,
    a_ii: Any,
    a_jj: Any,
    d_ii: Any,
    d_jj: Any,
    p_i: Any,
    p_j: Any,
    b_ij: Any,
    kappa: Any,
) -> CertReceipt:
    """Bit-exact mirror of Lean `ToroidalPPT2.verifyToroidalPPT2`."""
    ad = parse_exact_rat(ad_ij, field_name="ad_ij")
    aii = parse_exact_rat(a_ii, field_name="a_ii")
    ajj = parse_exact_rat(a_jj, field_name="a_jj")
    dii = parse_exact_rat(d_ii, field_name="d_ii")
    djj = parse_exact_rat(d_jj, field_name="d_jj")
    pi = parse_exact_rat(p_i, field_name="p_i")
    pj = parse_exact_rat(p_j, field_name="p_j")
    bij = parse_exact_rat(b_ij, field_name="b_ij")
    kap = parse_exact_rat(kappa, field_name="kappa")

    residual = ad - Fraction(2) * kap * pi * pj
    sq_lhs = ad * ad
    sq_rhs = Fraction(4) * (kap * kap) * aii * ajj * dii * djj
    choi_det = aii * ajj - bij * bij

    reason = "ok"
    valid = True
    if aii < 0 or ajj < 0 or choi_det < 0:
        valid = False
        reason = f"doc_choi_ppt_psd_violated: B_ij^2={bij * bij} > A_ii*A_jj={aii * ajj}"
    elif (
        ad < 0
        or dii < 0
        or djj < 0
        or pi < 0
        or pj < 0
        or kap < 1
        or pi * pi != aii * dii
        or pj * pj != ajj * djj
        or sq_lhs < sq_rhs
    ):
        valid = False
        reason = f"toroidal_mixing_insufficient: L_ij={residual}, sq_lhs={sq_lhs} < sq_rhs={sq_rhs}"

    return CertReceipt(
        schema="entanglecert-receipt-v1",
        pillar="EN1",
        valid=valid,
        reason=reason,
        inputs={
            "ad_ij": frac_to_str(ad),
            "a_ii": frac_to_str(aii),
            "a_jj": frac_to_str(ajj),
            "d_ii": frac_to_str(dii),
            "d_jj": frac_to_str(djj),
            "p_i": frac_to_str(pi),
            "p_j": frac_to_str(pj),
            "b_ij": frac_to_str(bij),
            "kappa": frac_to_str(kap),
        },
        outputs={
            "toroidal_residual": frac_to_str(residual),
            "sq_lhs": frac_to_str(sq_lhs),
            "sq_rhs": frac_to_str(sq_rhs),
            "choi_det": frac_to_str(choi_det),
        },
        witness={
            "choi_psd": aii >= 0 and ajj >= 0 and choi_det >= 0,
            "mixing_sq_ok": ad >= 0 and sq_lhs >= sq_rhs,
        },
    ).with_digest()


def verify_doc_composition_grid(
    A: QMatrix,
    B: QMatrix,
    C: QMatrix,
    D: QMatrix,
    E: QMatrix,
    F: QMatrix,
    kappa: Fraction,
) -> CertReceipt:
    """Certify a full `d x d` PPT DOC channel composition `Phi_{A,B,C} o Phi_{D,E,F}` is EB."""
    d = len(A)
    if kappa < 1:
        return CertReceipt(
            schema="entanglecert-receipt-v1",
            pillar="EN1",
            valid=False,
            reason="toroidal_mixing_insufficient: kappa < 1",
            inputs={"d": str(d), "kappa": frac_to_str(kappa)},
            outputs={},
        ).with_digest()

    # Check CP / PPT block positivity for both DOC channels:
    # Diagonal entries >= 0, B, C, E, F symmetric PSD, and 2x2 Choi/PPT blocks
    for name, X, Y, Z in (("Phi1", A, B, C), ("Phi2", D, E, F)):
        for i in range(d):
            if X[i][i] < 0:
                return CertReceipt(
                    schema="entanglecert-receipt-v1",
                    pillar="EN1",
                    valid=False,
                    reason=f"doc_choi_ppt_psd_violated: {name} negative diagonal at {i}",
                    inputs={"d": str(d), "kappa": frac_to_str(kappa)},
                    outputs={},
                ).with_digest()
            for j in range(d):
                if X[i][j] < 0:
                    return CertReceipt(
                        schema="entanglecert-receipt-v1",
                        pillar="EN1",
                        valid=False,
                        reason=f"doc_choi_ppt_psd_violated: {name} negative A[{i},{j}]",
                        inputs={"d": str(d), "kappa": frac_to_str(kappa)},
                        outputs={},
                    ).with_digest()
                if i != j and (
                    Y[i][j] * Y[i][j] > X[i][i] * X[j][j] or Z[i][j] * Z[i][j] > X[i][i] * X[j][j]
                ):
                    return CertReceipt(
                        schema="entanglecert-receipt-v1",
                        pillar="EN1",
                        valid=False,
                        reason=f"doc_choi_ppt_psd_violated: {name} 2x2 block ({i},{j}) fails B/C^2 <= A_ii*A_jj",
                        inputs={"d": str(d), "kappa": frac_to_str(kappa)},
                        outputs={"bad_pair": f"({i},{j})"},
                    ).with_digest()
        for mat_name, mat in ((f"{name}.B", Y), (f"{name}.C", Z)):
            v = ldlt_verify_psd_q(mat)
            if not v.is_psd:
                return CertReceipt(
                    schema="entanglecert-receipt-v1",
                    pillar="EN1",
                    valid=False,
                    reason=f"doc_choi_ppt_psd_violated: {mat_name} not PSD ({v.reason})",
                    inputs={"d": str(d), "kappa": frac_to_str(kappa)},
                    outputs={},
                ).with_digest()

    AD = matmul_q(A, D)
    min_slack: Fraction | None = None
    failing_pairs: list[str] = []
    for i in range(d):
        for j in range(d):
            if i == j:
                continue
            lhs = AD[i][j] * AD[i][j]
            rhs = Fraction(4) * (kappa * kappa) * A[i][i] * A[j][j] * D[i][i] * D[j][j]
            slack = lhs - rhs
            if min_slack is None or slack < min_slack:
                min_slack = slack
            if AD[i][j] < 0 or slack < 0:
                failing_pairs.append(f"({i},{j})")

    valid = len(failing_pairs) == 0
    return CertReceipt(
        schema="entanglecert-receipt-v1",
        pillar="EN1",
        valid=valid,
        reason="ok" if valid else f"toroidal_mixing_insufficient: failed pairs {failing_pairs}",
        inputs={"d": str(d), "kappa": frac_to_str(kappa)},
        outputs={
            "min_sq_slack": frac_to_str(min_slack if min_slack is not None else Fraction(0)),
            "failed_pair_count": str(len(failing_pairs)),
        },
        witness={"failing_pairs": failing_pairs},
    ).with_digest()
