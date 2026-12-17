#!/usr/bin/env python3
"""Independent Z3 symbolic verification suite for EntangleCert v1.0.0.

Covers all 5 mathematical pillars (EN1a-EN5b) and all 10 concrete bug witnesses
(BUG1a-BUG5b) with anti-vacuity (`sat`), universal soundness (`unsat`), and
explicit counterexample refutation (`sat`) checks across QF_LRA, QF_NIA, and
QF_NRA theories. Fails closed on any `z3.unknown` or mismatch.
"""

from __future__ import annotations

import json
import sys
import time
from dataclasses import dataclass

import z3


@dataclass(frozen=True)
class Z3CheckResult:
    check_id: str
    pillar: str
    kind: str
    expected: str
    actual: str
    passed: bool
    elapsed_ms: float
    detail: str


def _run_check(
    check_id: str,
    pillar: str,
    kind: str,
    expected: str,
    constraints: list[z3.BoolRef],
    detail: str,
    timeout_ms: int = 15000,
) -> Z3CheckResult:
    solver = z3.Solver()
    solver.set("timeout", timeout_ms)
    solver.add(*constraints)
    t0 = time.perf_counter()
    res = solver.check()
    dt_ms = (time.perf_counter() - t0) * 1000.0
    actual = str(res)
    passed = actual == expected and actual != "unknown"
    return Z3CheckResult(
        check_id=check_id,
        pillar=pillar,
        kind=kind,
        expected=expected,
        actual=actual,
        passed=passed,
        elapsed_ms=round(dt_ms, 3),
        detail=detail,
    )


def run_all_z3_checks() -> list[Z3CheckResult]:
    """Execute >= 34 independent Z3 checks covering EN1a-EN5b + BUG1a-BUG5b."""
    results: list[Z3CheckResult] = []
    q = z3.Q

    # =========================================================================
    # Pillar EN1: Toroidal PPT-Squared DOC Composition (arXiv:2609.32979)
    # =========================================================================
    ad_ij, a_ii, a_jj, d_ii, d_jj, p_i, p_j, kappa = z3.Reals(
        "ad_ij a_ii a_jj d_ii d_jj p_i p_j kappa"
    )
    en1a_hyp = [
        ad_ij >= 0,
        a_ii >= 0,
        a_jj >= 0,
        d_ii >= 0,
        d_jj >= 0,
        p_i >= 0,
        p_j >= 0,
        kappa >= 1,
        p_i * p_i == a_ii * d_ii,
        p_j * p_j == a_jj * d_jj,
        ad_ij * ad_ij >= 4 * kappa * kappa * a_ii * a_jj * d_ii * d_jj,
    ]
    results.append(
        _run_check(
            "Z3-01",
            "EN1a",
            "antivac",
            "sat",
            en1a_hyp,
            "EN1a hypotheses are satisfiable (non-vacuous)",
        )
    )
    results.append(
        _run_check(
            "Z3-02",
            "EN1a",
            "soundness",
            "unsat",
            en1a_hyp + [ad_ij - 2 * kappa * p_i * p_j < 0],
            "EN1a: squared toroidal mixing forces nonnegative residual L_ij >= 0",
        )
    )
    results.append(
        _run_check(
            "Z3-03",
            "EN1a",
            "bug_witness",
            "sat",
            [
                ad_ij == q(12, 25),
                a_ii == q(2, 5),
                a_jj == q(2, 5),
                d_ii == q(2, 5),
                d_jj == q(2, 5),
                p_i == q(2, 5),
                p_j == q(2, 5),
                kappa == 2,
                ad_ij - 2 * kappa * p_i * p_j == q(-4, 25),
                ad_ij * ad_ij < 4 * kappa * kappa * a_ii * a_jj * d_ii * d_jj,
            ],
            "BUG1a: Remark 1 d=4 fails universal m=2 (L_01 = -4/25 < 0)",
        )
    )

    b_ij, x, y = z3.Reals("b_ij x y")
    choi_quad = a_ii * x * x + 2 * b_ij * x * y + a_jj * y * y
    en1b_hyp = [a_ii >= 0, a_jj >= 0, b_ij * b_ij <= a_ii * a_jj]
    results.append(
        _run_check(
            "Z3-04",
            "EN1b",
            "antivac",
            "sat",
            en1b_hyp + [a_ii == q(2, 5), a_jj == q(2, 5), b_ij == q(2, 5)],
            "EN1b: Remark 1 DOC Choi/PPT block satisfies B_ij^2 <= A_ii*A_jj",
        )
    )
    results.append(
        _run_check(
            "Z3-05",
            "EN1b",
            "soundness",
            "unsat",
            en1b_hyp + [choi_quad < 0],
            "EN1b: 2x2 DOC Choi/PPT determinant condition implies quadratic PSD",
        )
    )
    results.append(
        _run_check(
            "Z3-06",
            "EN1b",
            "soundness",
            "unsat",
            [
                ad_ij == q(2, 5) * q(3, 5) + q(3, 5) * q(2, 5),
                z3.Not(
                    z3.And(
                        ad_ij == q(12, 25),
                        ad_ij * ad_ij < 16 * q(2, 5) ** 4,
                        ad_ij * ad_ij >= 4 * q(2, 5) ** 4,
                    )
                ),
            ],
            "EN1b: Remark 1 d=4 strict separation between universal m=2 and rank-1 kappa=1",
        )
    )
    results.append(
        _run_check(
            "Z3-07",
            "EN1b",
            "bug_witness",
            "sat",
            [
                a_ii == q(2, 5),
                a_jj == q(2, 5),
                b_ij == q(3, 5),
                x == 1,
                y == -1,
                b_ij * b_ij > a_ii * a_jj,
                choi_quad == q(-2, 5),
                choi_quad < 0,
            ],
            "BUG1b: over-coherent B_01=3/5 produces negative Choi quadratic -2/5",
        )
    )

    # =========================================================================
    # Pillar EN2: NPT Bound Entanglement d >= 3 & 2-Qubit PPT Bell Cap (2611.34921)
    # =========================================================================
    d_int = z3.Int("d_int")
    alpha, beta = z3.Reals("alpha beta")
    d_real = z3.ToReal(d_int)
    werner_tr = alpha * d_real * d_real + beta * d_real
    pt_phi = alpha + beta * d_real
    swap_p = -(alpha * d_real + beta * d_real * d_real)
    en2a_hyp = [
        d_int >= 3,
        werner_tr == 1,
        alpha + beta >= 0,
        alpha - beta >= 0,
    ]
    results.append(
        _run_check(
            "Z3-08",
            "EN2a",
            "antivac",
            "sat",
            en2a_hyp + [pt_phi < 0],
            "EN2a: Werner NPT hypotheses are satisfiable for d >= 3",
        )
    )
    results.append(
        _run_check(
            "Z3-09",
            "EN2a",
            "soundness",
            "unsat",
            [d_int >= 3, (pt_phi < 0) != (swap_p > 0)],
            "EN2a: exact equivalence alpha + d*beta < 0 <-> p(omega) > 0",
        )
    )
    results.append(
        _run_check(
            "Z3-10",
            "EN2a",
            "soundness",
            "unsat",
            [
                d_int >= 3,
                alpha == (d_real - 1) / ((d_real - 1) * d_real * d_real - d_real),
                beta == -1 / ((d_real - 1) * d_real * d_real - d_real),
                z3.Not(
                    z3.And(
                        werner_tr == 1,
                        alpha + beta >= 0,
                        alpha - beta >= 0,
                        pt_phi < 0,
                        swap_p > 0,
                    )
                ),
            ],
            "EN2a: Theorem 2 parametric witness ((d-1)I - SWAP)/((d-1)d^2 - d) is valid NPT for all d >= 3",
        )
    )
    results.append(
        _run_check(
            "Z3-11",
            "EN2a",
            "soundness",
            "unsat",
            [
                z3.Not(
                    z3.And(
                        q(1579, 12582) * 9 + q(-543, 12582) * 3 == 1,
                        -(q(1579, 12582) * 3 + q(-543, 12582) * 9) == q(25, 2097),
                        q(47, 2960) * 64 + q(-6, 2960) * 8 == 1,
                        -(q(47, 2960) * 8 + q(-6, 2960) * 64) == q(1, 370),
                    )
                )
            ],
            "EN2a: Theorem 2 concrete rational witnesses for d=3 and d=8",
        )
    )
    results.append(
        _run_check(
            "Z3-12",
            "EN2a",
            "bug_witness",
            "sat",
            [
                d_int == 8,
                alpha == q(47, 3056),
                beta == q(6, 3056),
                werner_tr == 1,
                pt_phi > 0,
                swap_p < 0,
            ],
            "BUG2a: separable d=8 Werner (47I + 6SWAP)/3056 has p(omega) < 0",
        )
    )

    p0, p1, p2, p3, c = z3.Reals("p0 p1 p2 p3 c")
    en2b_hyp = [
        p0 >= 0,
        p1 >= 0,
        p2 >= 0,
        p3 >= 0,
        p0 + p1 + p2 + p3 == 1,
        c * c <= p1 * p2,
    ]
    bell_f = (p0 + p3 + 2 * c) / 2
    results.append(
        _run_check(
            "Z3-13",
            "EN2b",
            "antivac",
            "sat",
            en2b_hyp + [bell_f == q(1, 2)],
            "EN2b: 2-qubit PPT Bell fidelity attains sharp boundary F = 1/2",
        )
    )
    results.append(
        _run_check(
            "Z3-14",
            "EN2b",
            "soundness",
            "unsat",
            en2b_hyp + [bell_f > q(1, 2)],
            "EN2b: c^2 <= p1*p2 forces 2-qubit PPT Bell fidelity F <= 1/2",
        )
    )
    results.append(
        _run_check(
            "Z3-15",
            "EN2b",
            "bug_witness",
            "sat",
            [
                p0 == q(3, 8),
                p1 == q(1, 8),
                p2 == q(1, 8),
                p3 == q(3, 8),
                c == q(1, 4),
                p0 + p1 + p2 + p3 == 1,
                c * c > p1 * p2,
                bell_f == q(5, 8),
                bell_f > q(1, 2),
            ],
            "BUG2b: NPT isotropic state breaks c^2 <= p1*p2 and achieves F = 5/8 > 1/2",
        )
    )

    # =========================================================================
    # Pillar EN3: PPT Cost Plateau & 2-Extendibility Monogamy (2611.12993, 2410.21393)
    # =========================================================================
    m00, m01, m11 = z3.Reals("m00 m01 m11")
    en3a_hyp = [m00 >= 0, m11 >= 0, m00 * m11 >= m01 * m01]
    results.append(
        _run_check(
            "Z3-16",
            "EN3a",
            "antivac",
            "sat",
            en3a_hyp + [m00 + m11 > 0],
            "EN3a: PSD gap matrix constraints are satisfiable",
        )
    )
    results.append(
        _run_check(
            "Z3-17",
            "EN3a",
            "soundness",
            "unsat",
            en3a_hyp + [m00 + m11 == 0, z3.Or(m00 != 0, m11 != 0, m01 != 0)],
            "EN3a: zero trace on symmetric PSD gap M forces M = 0 identically",
        )
    )
    results.append(
        _run_check(
            "Z3-18",
            "EN3a",
            "bug_witness",
            "sat",
            [m00 == q(-1, 4), m11 == q(1, 8), m00 + m11 < 0],
            "BUG3a: negative trace drop forces indefinite gap M (m00 = -1/4 < 0)",
        )
    )

    u = [z3.Real(f"u{i}") for i in range(8)]
    norm_sq = sum(ui * ui for ui in u)
    phi_ab = q(1, 2) * ((u[0] + u[6]) ** 2 + (u[1] + u[7]) ** 2)
    phi_ae = q(1, 2) * ((u[0] + u[5]) ** 2 + (u[2] + u[7]) ** 2)
    sos_gap = q(1, 2) * (
        (u[0] - u[5] - u[6]) ** 2
        + (u[5] - u[6]) ** 2
        + (u[7] - u[1] - u[2]) ** 2
        + (u[1] - u[2]) ** 2
        + 3 * (u[3] ** 2 + u[4] ** 2)
    )
    results.append(
        _run_check(
            "Z3-19",
            "EN3b",
            "antivac",
            "sat",
            [u[0] == 2, u[5] == 1, u[6] == 1]
            + [u[i] == 0 for i in (1, 2, 3, 4, 7)]
            + [sos_gap == 0, phi_ab == q(3, 4) * norm_sq, phi_ae == q(3, 4) * norm_sq],
            "EN3b: sharp vector u*=(2,0,0,0,0,1,1,0) attains F = 3/4 with zero SOS gap",
        )
    )
    results.append(
        _run_check(
            "Z3-20",
            "EN3b",
            "soundness",
            "unsat",
            [q(3, 2) * norm_sq - (phi_ab + phi_ae) != sos_gap],
            "EN3b: exact 3-qubit block-SOS operator identity 3/2 I - (Phi_AB + Phi_AE) == SOS",
        )
    )
    f_ab, f_ae, n2, gap = z3.Reals("f_ab f_ae n2 gap")
    results.append(
        _run_check(
            "Z3-21",
            "EN3b",
            "soundness",
            "unsat",
            [
                n2 == 1,
                f_ab == f_ae,
                q(3, 2) * n2 - (f_ab + f_ae) == gap,
                gap >= 0,
                f_ab > q(3, 4),
            ],
            "EN3b: symmetric 2-extendibility + block-SOS nonnegativity implies Bell fidelity F <= 3/4",
        )
    )
    results.append(
        _run_check(
            "Z3-22",
            "EN3b",
            "bug_witness",
            "sat",
            [
                z3.Real("F_bell") == 1,
                2 * z3.Real("F_bell") > q(3, 2),
                q(5, 8) > q(1, 2),
                q(5, 8) <= q(3, 4),
            ],
            "BUG3b: Bell state F=1 breaches 2F<=3/2 while isotropic F=5/8 lies in (1/2, 3/4]",
        )
    )

    # =========================================================================
    # Pillar EN4: Synchronous NPA CHSH Tsirelson SOS & Threshold Mixing
    # =========================================================================
    a_g, b_g, e00, e01, e10, e11 = z3.Reals("a_g b_g e00 e01 e10 e11")
    B = e00 + e01 + e10 - e11
    G = [
        [1, a_g, e00, e01],
        [a_g, 1, e10, e11],
        [e00, e10, 1, b_g],
        [e01, e11, b_g, 1],
    ]
    u0 = [B / 2, 0, -1, -1]
    u1 = [0, B / 2, -1, 1]

    def quad4(mat, vec):
        return sum(vec[i] * mat[i][j] * vec[j] for i in range(4) for j in range(4))

    q0 = quad4(G, u0)
    q1 = quad4(G, u1)
    results.append(
        _run_check(
            "Z3-23",
            "EN4a",
            "antivac",
            "sat",
            [
                a_g == 0,
                b_g == 0,
                e00 == q(7, 10),
                e01 == q(7, 10),
                e10 == q(7, 10),
                e11 == q(-7, 10),
                q0 >= 0,
                q1 >= 0,
                B * B > 4,
                B * B <= 8,
            ],
            "EN4a: rational quantum witness e=7/10 satisfies 4 < B^2 = 196/25 <= 8",
        )
    )
    results.append(
        _run_check(
            "Z3-24",
            "EN4a",
            "soundness",
            "unsat",
            [q0 + q1 != 4 - (B * B) / 2],
            "EN4a: pure-Q level-1 NPA CHSH SOS identity u0^T G u0 + u1^T G u1 == 4 - B^2/2",
        )
    )
    results.append(
        _run_check(
            "Z3-25",
            "EN4a",
            "soundness",
            "unsat",
            [q0 >= 0, q1 >= 0, B * B > 8],
            "EN4a: PSD level-1 NPA Gram matrix implies Tsirelson bound B^2 <= 8",
        )
    )
    results.append(
        _run_check(
            "Z3-26",
            "EN4a",
            "bug_witness",
            "sat",
            [e00 == 1, e01 == 1, e10 == 1, e11 == -1, B == 4, q0 + q1 == -4, q0 + q1 < 0],
            "BUG4a: Popescu-Rohrlich box B=4 yields negative SOS sum -4 < 0",
        )
    )

    omega, theta = z3.Reals("omega theta")
    omega_hi = omega / (2 * theta)
    omega_lo = 1 - (1 - omega) / (2 * (1 - theta))
    results.append(
        _run_check(
            "Z3-27",
            "EN4b",
            "antivac",
            "sat",
            [omega == q(1, 3), theta == q(1, 4), omega_lo == q(5, 9), omega_lo > q(1, 2)],
            "EN4b: low-threshold mixing maps (omega=1/3, theta=1/4) -> 5/9 > 1/2",
        )
    )
    results.append(
        _run_check(
            "Z3-28",
            "EN4b",
            "soundness",
            "unsat",
            [
                omega >= 0,
                omega <= 1,
                theta >= q(1, 2),
                theta <= 1,
                z3.Not(
                    z3.And(
                        omega_hi >= 0,
                        omega_hi <= 1,
                        (omega > theta) == (omega_hi > q(1, 2)),
                    )
                ),
            ],
            "EN4b: high-threshold branch preserves [0,1] and omega > theta <-> omega' > 1/2",
        )
    )
    results.append(
        _run_check(
            "Z3-29",
            "EN4b",
            "soundness",
            "unsat",
            [
                omega >= 0,
                omega <= 1,
                theta >= 0,
                theta < q(1, 2),
                z3.Not(
                    z3.And(
                        omega_lo >= 0,
                        omega_lo <= 1,
                        (omega > theta) == (omega_lo > q(1, 2)),
                    )
                ),
            ],
            "EN4b: low-threshold branch preserves [0,1] and omega > theta <-> omega' > 1/2",
        )
    )
    results.append(
        _run_check(
            "Z3-30",
            "EN4b",
            "bug_witness",
            "sat",
            [omega == 1, theta == q(1, 4), omega_hi == 2, omega_hi > 1],
            "BUG4b: wrong high-threshold branch at theta=1/4 produces invalid prob 2 > 1",
        )
    )

    # =========================================================================
    # Pillar EN5: Non-Markovianity Witnesses & GKSL Kossakowski Physicality
    # =========================================================================
    cm0, cm1, cn0, cn1, w0, w1, lmin, lmax = z3.Reals("cm0 cm1 cn0 cn1 w0 w1 lmin lmax")
    span = lmax - lmin
    en5a_hyp = [
        lmin <= lmax,
        lmin <= w0,
        w0 <= lmax,
        lmin <= w1,
        w1 <= lmax,
        (cm0 - cn0) + (cm1 - cn1) == 0,
        cm0 * w0 + cm1 * w1 >= 0,
    ]
    abs_d0 = z3.If(cm0 - cn0 >= 0, cm0 - cn0, -(cm0 - cn0))
    abs_d1 = z3.If(cm1 - cn1 >= 0, cm1 - cn1, -(cm1 - cn1))
    results.append(
        _run_check(
            "Z3-31",
            "EN5a",
            "antivac",
            "sat",
            en5a_hyp
            + [
                cn0 == q(-1, 2),
                cn1 == q(1, 2),
                cm0 == 0,
                cm1 == 0,
                w0 == 1,
                w1 == 0,
                lmin == 0,
                lmax == 1,
            ],
            "EN5a: normalized non-Markovianity witness hypotheses are satisfiable",
        )
    )
    results.append(
        _run_check(
            "Z3-32",
            "EN5a",
            "soundness",
            "unsat",
            en5a_hyp + [-2 * (cn0 * w0 + cn1 * w1) > span * (abs_d0 + abs_d1)],
            "EN5a: cleared-denominator trace cancellation proves geometric D_T lower bound",
        )
    )
    results.append(
        _run_check(
            "Z3-33",
            "EN5a",
            "bug_witness",
            "sat",
            [
                cn0 == q(-1, 2),
                cn1 == q(1, 2),
                cm0 == 0,
                cm1 == 0,
                w0 == 2,
                w1 == 0,
                lmin == 0,
                lmax == 1,
                w0 > lmax,
                -2 * (cn0 * w0 + cn1 * w1) == 2,
                -2 * (cn0 * w0 + cn1 * w1) > span * (abs_d0 + abs_d1),
            ],
            "BUG5a: unnormalized 2x witness w=(2,0) inflates lower bound to 2 > 1 = span*2D_T",
        )
    )

    g1, gp, gphi, x1, y1, x2, y2, x3, y3 = z3.Reals("g1 gp gphi x1 y1 x2 y2 x3 y3")
    k_quad = (
        ((g1 + gp) / 2) * (x1 * x1 + y1 * y1 + x2 * x2 + y2 * y2)
        + (g1 - gp) * (y1 * x2 - x1 * y2)
        + gphi * (x3 * x3 + y3 * y3)
    )
    k_sos = (
        (g1 / 2) * ((x1 - y2) ** 2 + (y1 + x2) ** 2)
        + (gp / 2) * ((x1 + y2) ** 2 + (y1 - x2) ** 2)
        + gphi * (x3 * x3 + y3 * y3)
    )
    results.append(
        _run_check(
            "Z3-34",
            "EN5b",
            "antivac",
            "sat",
            [
                g1 == q(1, 5),
                gp == 0,
                gphi == q(2, 5),
                x1 == 1,
                y1 == 0,
                x2 == 0,
                y2 == 1,
                x3 == 0,
                y3 == 0,
                k_quad == 0,
            ],
            "EN5b: non-heating boundary (g1=1/5, gp=0, gphi=2/5) attains exact 0 on (x1=1,y2=1)",
        )
    )
    results.append(
        _run_check(
            "Z3-35",
            "EN5b",
            "soundness",
            "unsat",
            [k_quad != k_sos],
            "EN5b: exact qubit GKSL Kossakowski SOS identity holds identically",
        )
    )
    results.append(
        _run_check(
            "Z3-36",
            "EN5b",
            "soundness",
            "unsat",
            [g1 >= 0, gp >= 0, gphi >= 0, k_quad < 0],
            "EN5b: nonnegative Lindblad rates imply Kossakowski PSD z* K z >= 0",
        )
    )
    results.append(
        _run_check(
            "Z3-37",
            "EN5b",
            "bug_witness",
            "sat",
            [
                g1 == q(1, 5),
                gp == q(-1, 100),
                gphi == q(2, 5),
                x1 == 1,
                y1 == 0,
                x2 == 0,
                y2 == 1,
                x3 == 0,
                y3 == 0,
                k_quad == q(-1, 50),
                k_quad < 0,
            ],
            "BUG5b: negative heating rate gp=-1/100 yields negative Kossakowski form -1/50 < 0",
        )
    )

    return results


def main() -> int:
    t0 = time.perf_counter()
    results = run_all_z3_checks()
    total_ms = round((time.perf_counter() - t0) * 1000.0, 2)
    passed_count = sum(1 for r in results if r.passed)
    payload = {
        "schema": "entanglecert-z3-report-v1",
        "total_checks": len(results),
        "passed_checks": passed_count,
        "all_passed": passed_count == len(results),
        "elapsed_ms": total_ms,
        "checks": [r.__dict__ for r in results],
    }
    print(json.dumps(payload, indent=2))
    return 0 if passed_count == len(results) else 1


if __name__ == "__main__":
    sys.exit(main())
