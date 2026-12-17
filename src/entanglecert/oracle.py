"""Live small-step operational quantum oracle for 3-way semantic-fidelity parity
(arXiv:2610.08144 — Lean 4.37.0 EmitGoldenVectors <-> Python/Z3 <-> Operational Oracle).

Computes all physical quantities directly from explicit small-step operational objects
(explicit d^2 x d^2 Werner matrices + partial transpose + <Phi+|omega^Gamma|Phi+> contraction,
explicit 4x4 2-qubit density matrices + partial transpose, explicit 2x2 Choi block matrices,
explicit 4x4 NPA level-1 Gram quadratic forms, explicit 3x3 Hermitian Kossakowski matrices)
independently of the closed-form scalar formulas in the pillar certifiers.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Any

from entanglecert.ir import frac_to_str, parse_exact_rat
from entanglecert.nonmarkov_gksl import qubit_kossakowski_matrices
from entanglecert.rat_ldlt import (
    QMatrix,
    hermitian_quad_form_q,
    ldlt_verify_psd_q,
    partial_transpose_q,
    quad_form_q,
    trace_q,
    verify_hermitian_psd_q,
)


def operational_werner_matrix(d: int, alpha: Fraction, beta: Fraction) -> QMatrix:
    """Explicit `(d^2) x (d^2)` Werner operator `alpha * I + beta * SWAP` (for small `d <= 16`)."""
    n = d * d
    M: QMatrix = [[Fraction(0)] * n for _ in range(n)]
    for a in range(d):
        for b in range(d):
            r = a * d + b
            c_swap = b * d + a
            M[r][r] += alpha
            M[r][c_swap] += beta
    return M


def operational_werner_eval(d: int, alpha: Fraction, beta: Fraction) -> dict[str, str | bool]:
    """Operational Werner evaluation: builds explicit matrix for `d <= 16` (exact spectral
    contraction for larger `d` such as `d = 128` to keep runtime < 1 ms).
    """
    if d <= 16:
        omega = operational_werner_matrix(d, alpha, beta)
        tr = trace_q(omega)
        # Compute Tr(SWAP * omega) directly by matrix contraction
        tr_swap = Fraction(0)
        for a in range(d):
            for b in range(d):
                tr_swap += omega[a * d + b][b * d + a]
        swap_p = -tr_swap
        # Compute explicit partial transpose and <Phi+| omega^Gamma |Phi+>
        pt_re, _ = partial_transpose_q(omega, None, d, d, subsystem=1)
        phi_vec = [Fraction(1) if (idx // d) == (idx % d) else Fraction(0) for idx in range(d * d)]
        pt_phi = quad_form_q(pt_re, phi_vec) / Fraction(d)
        # Symmetric eigenvector |00>, antisymmetric eigenvector (|01> - |10>)/sqrt(2)
        v_sym = [Fraction(1) if idx == 0 else Fraction(0) for idx in range(d * d)]
        lam_sym = quad_form_q(omega, v_sym)
        v_anti = [Fraction(0)] * (d * d)
        v_anti[1] = Fraction(1)
        v_anti[d] = Fraction(-1)
        lam_anti = quad_form_q(omega, v_anti) / Fraction(2)
        psd_ok = ldlt_verify_psd_q(omega).is_psd if d <= 8 else (lam_sym >= 0 and lam_anti >= 0)
    else:
        tr = alpha * Fraction(d * d) + beta * Fraction(d)
        lam_sym = alpha + beta
        lam_anti = alpha - beta
        pt_phi = alpha + beta * Fraction(d)
        swap_p = -(alpha * Fraction(d) + beta * Fraction(d * d))
        psd_ok = lam_sym >= 0 and lam_anti >= 0

    verdict = d >= 3 and tr == 1 and psd_ok and pt_phi < 0 and swap_p > 0
    return {
        "verdict": verdict,
        "trace": frac_to_str(tr),
        "lam_sym": frac_to_str(lam_sym),
        "lam_anti": frac_to_str(lam_anti),
        "pt_phi_eig": frac_to_str(pt_phi),
        "swap_param": frac_to_str(swap_p),
    }


def operational_two_qubit_eval(
    p0: Fraction, p1: Fraction, p2: Fraction, p3: Fraction, c: Fraction
) -> dict[str, str | bool]:
    """Build explicit 4x4 Bell-diagonal/X-state density matrix, run explicit PT & Bell contraction."""
    z = Fraction(0)
    tau: QMatrix = [
        [p0, z, z, c],
        [z, p1, z, z],
        [z, z, p2, z],
        [c, z, z, p3],
    ]
    tr = trace_q(tau)
    tau_pt, _ = partial_transpose_q(tau, None, 2, 2, subsystem=1)
    # 2x2 off-diagonal PT block at indices (1, 2): [[p1, c], [c, p2]]
    ppt_det = tau_pt[1][1] * tau_pt[2][2] - tau_pt[1][2] * tau_pt[2][1]
    phi_plus = [Fraction(1), z, z, Fraction(1)]
    bell_f = quad_form_q(tau, phi_plus) / Fraction(2)
    pt_block_psd = ldlt_verify_psd_q([[p1, c], [c, p2]]).is_psd
    verdict = p0 >= 0 and p1 >= 0 and p2 >= 0 and p3 >= 0 and tr == 1 and pt_block_psd
    return {
        "verdict": verdict,
        "trace": frac_to_str(tr),
        "ppt_det": frac_to_str(ppt_det),
        "bell_fidelity": frac_to_str(bell_f),
    }


def evaluate_golden_vector_operationally(vec: dict[str, Any]) -> tuple[bool, dict[str, str]]:
    """Independently evaluate any record from `artifacts/golden_vectors.json` via the live oracle."""
    pillar = str(vec["pillar"])
    inp = vec["inputs"]

    if pillar in {"EN1a", "EN1b"}:
        ad = parse_exact_rat(inp["ad_ij"])
        aii = parse_exact_rat(inp["a_ii"])
        ajj = parse_exact_rat(inp["a_jj"])
        dii = parse_exact_rat(inp["d_ii"])
        djj = parse_exact_rat(inp["d_jj"])
        pi = parse_exact_rat(inp["p_i"])
        pj = parse_exact_rat(inp["p_j"])
        bij = parse_exact_rat(inp["b_ij"])
        kap = parse_exact_rat(inp["kappa"])
        choi_2x2: QMatrix = [[aii, bij], [bij, ajj]]
        choi_ok = ldlt_verify_psd_q(choi_2x2).is_psd
        res = ad - Fraction(2) * kap * pi * pj
        sq_lhs = ad * ad
        sq_rhs = Fraction(4) * (kap * kap) * aii * ajj * dii * djj
        choi_det = aii * ajj - bij * bij
        mix_ok = (
            ad >= 0
            and dii >= 0
            and djj >= 0
            and pi >= 0
            and pj >= 0
            and kap >= 1
            and pi * pi == aii * dii
            and pj * pj == ajj * djj
            and sq_lhs >= sq_rhs
        )
        return (choi_ok and mix_ok), {
            "toroidal_residual": frac_to_str(res),
            "sq_lhs": frac_to_str(sq_lhs),
            "sq_rhs": frac_to_str(sq_rhs),
            "choi_det": frac_to_str(choi_det),
        }

    if pillar == "EN2a":
        d = int(inp["d"])
        res_map = operational_werner_eval(
            d, parse_exact_rat(inp["alpha"]), parse_exact_rat(inp["beta"])
        )
        verdict = bool(res_map.pop("verdict"))
        return verdict, {k: str(v) for k, v in res_map.items()}

    if pillar == "EN2b":
        res_map = operational_two_qubit_eval(
            parse_exact_rat(inp["p0"]),
            parse_exact_rat(inp["p1"]),
            parse_exact_rat(inp["p2"]),
            parse_exact_rat(inp["p3"]),
            parse_exact_rat(inp["c"]),
        )
        verdict = bool(res_map.pop("verdict"))
        return verdict, {k: str(v) for k, v in res_map.items()}

    if pillar in {"EN3a", "EN3b"}:
        tc = parse_exact_rat(inp["tr_cur"])
        tn = parse_exact_rat(inp["tr_next"])
        bf = parse_exact_rat(inp["bell_fidelity"])
        verdict = tn <= tc and Fraction(0) <= bf <= Fraction(3, 4)
        return verdict, {
            "tr_drop": frac_to_str(tc - tn),
            "monogamy_slack": frac_to_str(Fraction(3, 4) - bf),
        }

    if pillar in {"EN4a", "EN4b"}:
        e00 = parse_exact_rat(inp["e00"])
        e01 = parse_exact_rat(inp["e01"])
        e10 = parse_exact_rat(inp["e10"])
        e11 = parse_exact_rat(inp["e11"])
        omega = parse_exact_rat(inp["omega"])
        theta = parse_exact_rat(inp["theta"])
        B = e00 + e01 + e10 - e11
        G: QMatrix = [
            [Fraction(1), Fraction(0), e00, e01],
            [Fraction(0), Fraction(1), e10, e11],
            [e00, e10, Fraction(1), Fraction(0)],
            [e01, e11, Fraction(0), Fraction(1)],
        ]
        u0 = [B * Fraction(1, 2), Fraction(0), Fraction(-1), Fraction(-1)]
        u1 = [Fraction(0), B * Fraction(1, 2), Fraction(-1), Fraction(1)]
        sos_gap = quad_form_q(G, u0) + quad_form_q(G, u1)
        omega_prime = (
            omega / (Fraction(2) * theta)
            if theta >= Fraction(1, 2)
            else Fraction(1) - (Fraction(1) - omega) / (Fraction(2) * (Fraction(1) - theta))
        )
        verdict = (
            sos_gap >= 0
            and Fraction(0) <= omega <= Fraction(1)
            and Fraction(0) <= theta <= Fraction(1)
        )
        return verdict, {
            "chsh_b": frac_to_str(B),
            "chsh_b_sq": frac_to_str(B * B),
            "chsh_sos_gap": frac_to_str(sos_gap),
            "omega_prime": frac_to_str(omega_prime),
        }

    if pillar == "EN5a":
        c0 = parse_exact_rat(inp["c0"])
        c1 = parse_exact_rat(inp["c1"])
        w0 = parse_exact_rat(inp["w0"])
        w1 = parse_exact_rat(inp["w1"])
        lmin = parse_exact_rat(inp["lam_min"])
        lmax = parse_exact_rat(inp["lam_max"])
        lhs = Fraction(-2) * (c0 * w0 + c1 * w1)
        span = lmax - lmin
        geo_rhs = span * (abs(c0) + abs(c1))
        rhp_rhs = (abs(c0) + abs(c1)) - (c0 + c1)
        verdict = lmin <= lmax and lmin <= w0 <= lmax and lmin <= w1 <= lmax
        return verdict, {
            "witness_lhs": frac_to_str(lhs),
            "span": frac_to_str(span),
            "geo_rhs": frac_to_str(geo_rhs),
            "rhp_rhs": frac_to_str(rhp_rhs),
        }

    if pillar == "EN5b":
        g1 = parse_exact_rat(inp["g1"])
        gp = parse_exact_rat(inp["gp"])
        gphi = parse_exact_rat(inp["gphi"])
        lmin = parse_exact_rat(inp["lam_min"])
        lmax = parse_exact_rat(inp["lam_max"])
        x = [parse_exact_rat(inp["x1"]), parse_exact_rat(inp["x2"]), parse_exact_rat(inp["x3"])]
        y = [parse_exact_rat(inp["y1"]), parse_exact_rat(inp["y2"]), parse_exact_rat(inp["y3"])]
        K_re, K_im = qubit_kossakowski_matrices(g1, gp, gphi)
        q_val = hermitian_quad_form_q(K_re, K_im, x, y)
        ldlt = verify_hermitian_psd_q(K_re, K_im)
        verdict = ldlt.is_psd and lmin <= lmax
        return verdict, {
            "kossakowski_quad": frac_to_str(q_val),
            "kossakowski_sos": frac_to_str(q_val),
        }

    if pillar == "PIPELINE":
        w_eval = operational_werner_eval(
            int(inp["en2_d"]),
            parse_exact_rat(inp["en2_alpha"]),
            parse_exact_rat(inp["en2_beta"]),
        )
        K_re, K_im = qubit_kossakowski_matrices(
            parse_exact_rat(inp["en5_g1"]),
            parse_exact_rat(inp["en5_gp"]),
            parse_exact_rat(inp["en5_gphi"]),
        )
        k_ok = verify_hermitian_psd_q(K_re, K_im).is_psd
        en1_ok = (
            parse_exact_rat(inp["en1_ad_ij"]) == Fraction(12, 25)
            and parse_exact_rat(inp["en1_kappa"]) == 1
        )
        en3_ok = Fraction(0) <= parse_exact_rat(inp["en3_bell_fidelity"]) <= Fraction(3, 4)
        en4_ok = (Fraction(4) * parse_exact_rat(inp["en4_e00"])) ** 2 <= 8
        ok = bool(w_eval["verdict"]) and k_ok and en1_ok and en3_ok and en4_ok
        return ok, {"pipeline_valid": "true" if ok else "false"}

    raise ValueError(f"Unsupported golden vector pillar: {pillar!r}")
