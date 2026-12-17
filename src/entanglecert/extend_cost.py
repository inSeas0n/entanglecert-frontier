"""Pillar EN3: PPT Entanglement-Cost Termination & Two-Extendibility Monogamy
(arXiv:2611.12993 & arXiv:2410.21393).

Zero-float exact-Q verification of:
- EN3a: PPT entanglement-cost SDP chain trace monotonicity & zero-trace PSD plateau collapse.
- EN3b: Exact 3-qubit block-SOS monogamy cap `F(rho_AB, Phi+) <= 3/4`, swap-symmetry and
        partial-trace consistency on `8x8` 3-qubit extensions `omega_ABE`, and Remark 1
        entangled-yet-2-extendible isotropic witness `F = 5/8`.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Any

from entanglecert.ir import CertReceipt, frac_to_str, parse_exact_rat
from entanglecert.rat_ldlt import (
    QMatrix,
    ldlt_verify_psd_q,
    partial_trace_q,
    partial_transpose_q,
    trace_q,
)


def verify_extend_cost_scalar(tr_cur: Any, tr_next: Any, bell_fidelity: Any) -> CertReceipt:
    """Bit-exact mirror of Lean `ExtendCost.verifyExtendCost`."""
    tc = parse_exact_rat(tr_cur, field_name="tr_cur")
    tn = parse_exact_rat(tr_next, field_name="tr_next")
    bf = parse_exact_rat(bell_fidelity, field_name="bell_fidelity")

    tr_drop = tc - tn
    mono_slack = Fraction(3, 4) - bf

    valid = True
    reason = "ok"
    if tn > tc:
        valid = False
        reason = f"ppt_cost_chain_not_psd_or_gap_nonzero: tr_next={tn} > tr_cur={tc}"
    elif bf < 0 or bf > Fraction(3, 4):
        valid = False
        reason = f"two_ext_monogamy_or_swap_violated: bell_fidelity={bf} not in [0, 3/4]"

    return CertReceipt(
        schema="entanglecert-receipt-v1",
        pillar="EN3",
        valid=valid,
        reason=reason,
        inputs={
            "tr_cur": frac_to_str(tc),
            "tr_next": frac_to_str(tn),
            "bell_fidelity": frac_to_str(bf),
        },
        outputs={
            "tr_drop": frac_to_str(tr_drop),
            "monogamy_slack": frac_to_str(mono_slack),
        },
        witness={
            "plateau_reached": tr_drop == 0,
            "monogamy_ok": Fraction(0) <= bf <= Fraction(3, 4),
        },
    ).with_digest()


def verify_ppt_cost_chain_step(
    S_prev: QMatrix,
    S_cur: QMatrix,
    d_a: int,
    d_b: int,
    *,
    require_plateau: bool = False,
) -> CertReceipt:
    """Certify a real symmetric PPT entanglement-cost step `S_cur >= +- S_prev^Gamma`."""
    n = d_a * d_b
    if len(S_prev) != n or len(S_cur) != n:
        return CertReceipt(
            schema="entanglecert-receipt-v1",
            pillar="EN3a",
            valid=False,
            reason=f"ppt_cost_chain_not_psd_or_gap_nonzero: dimension mismatch for {d_a}x{d_b}",
            inputs={"d_a": str(d_a), "d_b": str(d_b)},
            outputs={},
        ).with_digest()

    pt_prev, _ = partial_transpose_q(S_prev, None, d_a, d_b, subsystem=1)
    gap_plus: QMatrix = [[S_cur[i][j] - pt_prev[i][j] for j in range(n)] for i in range(n)]
    gap_minus: QMatrix = [[S_cur[i][j] + pt_prev[i][j] for j in range(n)] for i in range(n)]

    v_plus = ldlt_verify_psd_q(gap_plus)
    v_minus = ldlt_verify_psd_q(gap_minus)
    tr_prev = trace_q(S_prev)
    tr_cur = trace_q(S_cur)
    tr_gap = trace_q(gap_plus)
    gap_zero = all(gap_plus[i][j] == 0 for i in range(n) for j in range(n))

    valid = True
    reason = "ok"
    if not v_plus.is_psd:
        valid = False
        reason = (
            f"ppt_cost_chain_not_psd_or_gap_nonzero: S_cur - S_prev^Gamma not PSD ({v_plus.reason})"
        )
    elif not v_minus.is_psd:
        valid = False
        reason = f"ppt_cost_chain_not_psd_or_gap_nonzero: S_cur + S_prev^Gamma not PSD ({v_minus.reason})"
    elif tr_cur < tr_prev:
        valid = False
        reason = f"ppt_cost_chain_not_psd_or_gap_nonzero: Tr(S_cur)={tr_cur} < Tr(S_prev)={tr_prev}"
    elif require_plateau and (tr_gap != 0 or not gap_zero):
        valid = False
        reason = f"ppt_cost_chain_not_psd_or_gap_nonzero: Tr(gap)={tr_gap}, gap_zero={gap_zero}"

    return CertReceipt(
        schema="entanglecert-receipt-v1",
        pillar="EN3a",
        valid=valid,
        reason=reason,
        inputs={"d_a": str(d_a), "d_b": str(d_b), "require_plateau": str(require_plateau).lower()},
        outputs={
            "tr_prev": frac_to_str(tr_prev),
            "tr_cur": frac_to_str(tr_cur),
            "tr_gap": frac_to_str(tr_gap),
            "plateau_collapsed": str(tr_gap == 0 and gap_zero).lower(),
        },
        witness={
            "gap_plus_psd": v_plus.is_psd,
            "gap_minus_psd": v_minus.is_psd,
            "gap_identically_zero": gap_zero,
        },
    ).with_digest()


def _swap_be_index(idx: int) -> int:
    """Swap qubits B and E in 3-qubit basis index `4*a + 2*b + e`."""
    a = (idx >> 2) & 1
    b = (idx >> 1) & 1
    e = idx & 1
    return (a << 2) | (e << 1) | b


def bell_fidelity_2qubit(rho: QMatrix) -> Fraction:
    """Exact `<Phi+| rho |Phi+>` on a 4x4 real symmetric 2-qubit density matrix."""
    return Fraction(1, 2) * (rho[0][0] + rho[0][3] + rho[3][0] + rho[3][3])


def isotropic_remark1_extension() -> tuple[QMatrix, QMatrix]:
    """Construct Remark 1 (`2410.21393`) exact-Q `(rho_AB, omega_ABE)` with `F = 5/8`.

    `omega_ABE = (1/4) (Phi_AB x I_E + Phi_AE x I_B)`, `Tr_E(omega_ABE) = (1/2) Phi_AB + (1/8) I_4`.
    """
    z = Fraction(0)
    q18 = Fraction(1, 8)
    omega: QMatrix = [[z] * 8 for _ in range(8)]
    # Phi_AB x I_E = (1/2) (|00><00| + |00><11| + |11><00| + |11><11|) x (|0><0| + |1><1|)
    # Indices: (0,0,e)->e, (1,1,e)->6+e
    for e in (0, 1):
        i0, i1 = e, 6 + e
        for r in (i0, i1):
            for c in (i0, i1):
                omega[r][c] += q18
    # Phi_AE x I_B: (a=0,b,e=0)->2b, (a=1,b,e=1)->4+2b+1 = 5+2b
    for b in (0, 1):
        i0, i1 = 2 * b, 5 + 2 * b
        for r in (i0, i1):
            for c in (i0, i1):
                omega[r][c] += q18

    rho_ab, _ = partial_trace_q(omega, None, 4, 2, trace_out=1)
    return rho_ab, omega


def verify_two_extension_3qubit(rho_ab: QMatrix, omega_abe: QMatrix) -> CertReceipt:
    """Certify an `8x8` exact-Q symmetric 2-extension `omega_ABE` of a `4x4` 2-qubit `rho_AB`."""
    if len(rho_ab) != 4 or len(omega_abe) != 8:
        return CertReceipt(
            schema="entanglecert-receipt-v1",
            pillar="EN3b",
            valid=False,
            reason="two_ext_monogamy_or_swap_violated: expected 4x4 rho_ab and 8x8 omega_abe",
            inputs={},
            outputs={},
        ).with_digest()

    v_psd = ldlt_verify_psd_q(omega_abe)
    tr_omega = trace_q(omega_abe)
    tr_e, _ = partial_trace_q(omega_abe, None, 4, 2, trace_out=1)
    marginal_ok = all(tr_e[i][j] == rho_ab[i][j] for i in range(4) for j in range(4))
    swap_ok = all(
        omega_abe[i][j] == omega_abe[_swap_be_index(i)][_swap_be_index(j)]
        for i in range(8)
        for j in range(8)
    )
    fid = bell_fidelity_2qubit(rho_ab)
    mono_ok = Fraction(0) <= fid <= Fraction(3, 4)

    valid = True
    reason = "ok"
    if not v_psd.is_psd:
        valid = False
        reason = f"two_ext_monogamy_or_swap_violated: omega_ABE not PSD ({v_psd.reason})"
    elif tr_omega != 1:
        valid = False
        reason = f"two_ext_monogamy_or_swap_violated: Tr(omega_ABE)={tr_omega} != 1"
    elif not swap_ok:
        valid = False
        reason = "two_ext_monogamy_or_swap_violated: omega_ABE not B<->E swap-symmetric"
    elif not marginal_ok:
        valid = False
        reason = "two_ext_monogamy_or_swap_violated: Tr_E(omega_ABE) != rho_AB"
    elif not mono_ok:
        valid = False
        reason = f"two_ext_monogamy_or_swap_violated: F={fid} exceeds 3/4"

    return CertReceipt(
        schema="entanglecert-receipt-v1",
        pillar="EN3b",
        valid=valid,
        reason=reason,
        inputs={"dim_rho": "4", "dim_omega": "8"},
        outputs={
            "trace_omega": frac_to_str(tr_omega),
            "bell_fidelity": frac_to_str(fid),
            "monogamy_slack": frac_to_str(Fraction(3, 4) - fid),
        },
        witness={
            "omega_psd": v_psd.is_psd,
            "swap_symmetric": swap_ok,
            "marginal_matches": marginal_ok,
            "monogamy_ok": mono_ok,
        },
    ).with_digest()
