"""Untrusted float64 SDP / eigenvalue discovery (Clarabel + SciPy/NumPy, strictly 0 B GPU)
paired with bounded-denominator `Fraction` rationalization and zero-float exact-Q verification.

Strict TCB boundary:
- Clarabel / SciPy runs ONLY as an untrusted candidate generator.
- Any Clarabel status other than `clarabel.SolverStatus.Solved` (including `AlmostSolved`,
  `ALMOST_OPTIMAL`, `NEARLY_FEASIBLE`, `PrimalInfeasible`, `NumericalError`) is rejected fail-closed.
- Every rationalized witness MUST pass exact-Q realified Hermitian `LDL^T` and exact linear
  constraints before acceptance.
"""

from __future__ import annotations

import math
import time
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

import clarabel
import numpy as np
import scipy.sparse as sp

from entanglecert.extend_cost import verify_ppt_cost_chain_step, verify_two_extension_3qubit
from entanglecert.ir import CertReceipt, frac_to_str
from entanglecert.nonmarkov_gksl import verify_kossakowski_matrix
from entanglecert.rat_ldlt import (
    QMatrix,
    ldlt_verify_psd_q,
    partial_transpose_q,
    rationalize_float_matrix,
)
from entanglecert.sync_npa import chsh_gram_q

_clarabel: Any = clarabel

REJECTED_STATUS_TOKENS = frozenset(
    {
        "ALMOST_OPTIMAL",
        "NEARLY_FEASIBLE",
        "ALMOSTSOLVED",
        "ALMOSTPRIMALINFEASIBLE",
        "ALMOSTDUALINFEASIBLE",
        "PRIMALINFEASIBLE",
        "DUALINFEASIBLE",
        "MAXITERATIONS",
        "MAXTIME",
        "NUMERICALERROR",
        "INSUFFICIENTPROGRESS",
        "UNSOLVED",
    }
)


def is_clarabel_status_strictly_solved(status: Any) -> bool:
    """Strictly accept ONLY exact `clarabel.SolverStatus.Solved` (never AlmostSolved/etc.)."""
    if status == _clarabel.SolverStatus.Solved:
        return True
    if isinstance(status, str):
        norm = status.strip().upper()
        if norm in REJECTED_STATUS_TOKENS:
            return False
        return norm in {"SOLVED", "OPTIMAL"}
    return False


def _svec_index(i: int, j: int) -> int:
    """Column-major upper-triangle index for `i <= j`."""
    if i > j:
        i, j = j, i
    return j * (j + 1) // 2 + i


def _svec_dim(n: int) -> int:
    return n * (n + 1) // 2


def _svec_scale(i: int, j: int) -> float:
    return 1.0 if i == j else math.sqrt(2.0)


def _matrix_to_svec(M: np.ndarray) -> np.ndarray:
    n = M.shape[0]
    out = np.zeros(_svec_dim(n), dtype=np.float64)
    for j in range(n):
        for i in range(j + 1):
            out[_svec_index(i, j)] = _svec_scale(i, j) * float(M[i, j])
    return out


def _qmatrix_to_float(M: QMatrix) -> np.ndarray:
    return np.array([[float(x) for x in row] for row in M], dtype=np.float64)


@dataclass(frozen=True)
class DiscoveryResult:
    certified: bool
    solver_status: str
    discovery_ms: float
    verify_ms: float
    receipt: CertReceipt
    rational_witness: dict[str, Any]


def discover_npa_chsh_gram(
    e00: Fraction,
    e01: Fraction,
    e10: Fraction,
    e11: Fraction,
    *,
    max_den: int = 10_000,
) -> DiscoveryResult:
    """Run Clarabel float64 SDP to maximize margin `t` s.t. `chshGram(a, b, e) - t I >= 0`,
    rationalize `(a, b)` into exact `Fraction`, and certify via exact-Q `LDL^T`.
    """
    t0 = time.perf_counter()
    # Variables x = [a, b, t]; minimize -t s.t. G(a, b, e) - t*I = s in PSD(4)
    # In Clarabel standard form: A x + s = b_vec => s = b_vec - A x
    # So b_vec = svec(G(0, 0, e)), A_a = -svec(E_01+E_10), A_b = -svec(E_23+E_32), A_t = +svec(I)
    n = 4
    m = _svec_dim(n)
    G0 = np.array(
        [
            [1.0, 0.0, float(e00), float(e01)],
            [0.0, 1.0, float(e10), float(e11)],
            [float(e00), float(e10), 1.0, 0.0],
            [float(e01), float(e11), 0.0, 1.0],
        ],
        dtype=np.float64,
    )
    b_vec = _matrix_to_svec(G0)
    rows: list[int] = []
    cols: list[int] = []
    vals: list[float] = []
    # col 0: a enters at (0, 1) with +a in G => -sqrt(2) in A
    rows.append(_svec_index(0, 1))
    cols.append(0)
    vals.append(-math.sqrt(2.0))
    # col 1: b enters at (2, 3) with +b in G => -sqrt(2) in A
    rows.append(_svec_index(2, 3))
    cols.append(1)
    vals.append(-math.sqrt(2.0))
    # col 2: -t * I in G => +1 on diagonal entries in A
    for k in range(n):
        rows.append(_svec_index(k, k))
        cols.append(2)
        vals.append(1.0)

    A = sp.csc_matrix((vals, (rows, cols)), shape=(m, 3))
    P = sp.csc_matrix((3, 3))
    q = np.array([0.0, 0.0, -1.0], dtype=np.float64)
    settings = _clarabel.DefaultSettings()
    settings.verbose = False
    sol = _clarabel.DefaultSolver(P, q, A, b_vec, [_clarabel.PSDTriangleConeT(n)], settings).solve()
    discovery_ms = (time.perf_counter() - t0) * 1000.0
    status_str = str(sol.status)

    tv0 = time.perf_counter()
    if not is_clarabel_status_strictly_solved(sol.status) or sol.x is None:
        receipt = CertReceipt(
            schema="entanglecert-receipt-v1",
            pillar="EN4a",
            valid=False,
            reason=f"clarabel_status_rejected: {status_str}",
            inputs={
                "e00": frac_to_str(e00),
                "e01": frac_to_str(e01),
                "e10": frac_to_str(e10),
                "e11": frac_to_str(e11),
            },
            outputs={"solver_status": status_str},
        ).with_digest()
        return DiscoveryResult(
            certified=False,
            solver_status=status_str,
            discovery_ms=round(discovery_ms, 3),
            verify_ms=round((time.perf_counter() - tv0) * 1000.0, 3),
            receipt=receipt,
            rational_witness={},
        )

    a_f, b_f, t_f = float(sol.x[0]), float(sol.x[1]), float(sol.x[2])
    if not (math.isfinite(a_f) and math.isfinite(b_f) and math.isfinite(t_f)):
        receipt = CertReceipt(
            schema="entanglecert-receipt-v1",
            pillar="EN4a",
            valid=False,
            reason="hermitian_or_exact_ldlt_or_finite_fail: non-finite Clarabel primal vector",
            inputs={
                "e00": frac_to_str(e00),
                "e01": frac_to_str(e01),
                "e10": frac_to_str(e10),
                "e11": frac_to_str(e11),
            },
            outputs={"solver_status": status_str},
        ).with_digest()
        return DiscoveryResult(
            certified=False,
            solver_status=status_str,
            discovery_ms=round(discovery_ms, 3),
            verify_ms=round((time.perf_counter() - tv0) * 1000.0, 3),
            receipt=receipt,
            rational_witness={},
        )

    a_q = Fraction(a_f).limit_denominator(max_den)
    b_q = Fraction(b_f).limit_denominator(max_den)
    G_q = chsh_gram_q(e00, e01, e10, e11, a_q, b_q)
    verdict = ldlt_verify_psd_q(G_q)
    verify_ms = (time.perf_counter() - tv0) * 1000.0

    receipt = CertReceipt(
        schema="entanglecert-receipt-v1",
        pillar="EN4a",
        valid=verdict.is_psd,
        reason="ok" if verdict.is_psd else f"npa_tsirelson_sos_refuted: {verdict.reason}",
        inputs={
            "e00": frac_to_str(e00),
            "e01": frac_to_str(e01),
            "e10": frac_to_str(e10),
            "e11": frac_to_str(e11),
        },
        outputs={
            "a": frac_to_str(a_q),
            "b": frac_to_str(b_q),
            "min_pivot": frac_to_str(min(verdict.pivots)) if verdict.pivots else "none",
            "clarabel_margin": f"{t_f:.6e}",
        },
        witness={"pivots": [frac_to_str(p) for p in verdict.pivots]},
    ).with_digest()
    return DiscoveryResult(
        certified=verdict.is_psd,
        solver_status=status_str,
        discovery_ms=round(discovery_ms, 3),
        verify_ms=round(verify_ms, 3),
        receipt=receipt,
        rational_witness={"a": frac_to_str(a_q), "b": frac_to_str(b_q)},
    )


def discover_ppt_cost_step(
    S_prev_q: QMatrix,
    d_a: int,
    d_b: int,
    *,
    max_den: int = 10_000,
    safety_shift: Fraction = Fraction(1, 100_000),
) -> DiscoveryResult:
    """Solve Clarabel float64 SDP `min Tr(S) s.t. S - S_prev^Gamma >= 0, S + S_prev^Gamma >= 0`,
    rationalize `S` to exact `Fraction` (strictly preserving exact-Q PSD via verified shift if
    boundary float rounding dips), and certify via `verify_ppt_cost_chain_step`.
    """
    n = d_a * d_b
    m = _svec_dim(n)
    pt_prev_q, _ = partial_transpose_q(S_prev_q, None, d_a, d_b, subsystem=1)
    pt_prev_f = _qmatrix_to_float(pt_prev_q)

    t0 = time.perf_counter()
    # Variables x = svec(S) of length m.
    # Cone 1: S - pt_prev = s1 >= 0 => -I * x + s1 = -svec(pt_prev)
    # Cone 2: S + pt_prev = s2 >= 0 => -I * x + s2 = +svec(pt_prev)
    q = np.zeros(m, dtype=np.float64)
    for k in range(n):
        q[_svec_index(k, k)] = 1.0
    neg_I = -sp.eye(m, format="csc")
    A = sp.vstack([neg_I, neg_I], format="csc")
    sv_pt = _matrix_to_svec(pt_prev_f)
    b_vec = np.concatenate([-sv_pt, sv_pt])
    P = sp.csc_matrix((m, m))
    settings = _clarabel.DefaultSettings()
    settings.verbose = False
    sol = _clarabel.DefaultSolver(
        P,
        q,
        A,
        b_vec,
        [_clarabel.PSDTriangleConeT(n), _clarabel.PSDTriangleConeT(n)],
        settings,
    ).solve()
    discovery_ms = (time.perf_counter() - t0) * 1000.0
    status_str = str(sol.status)

    tv0 = time.perf_counter()
    if not is_clarabel_status_strictly_solved(sol.status) or sol.x is None:
        receipt = CertReceipt(
            schema="entanglecert-receipt-v1",
            pillar="EN3a",
            valid=False,
            reason=f"clarabel_status_rejected: {status_str}",
            inputs={"d_a": str(d_a), "d_b": str(d_b)},
            outputs={"solver_status": status_str},
        ).with_digest()
        return DiscoveryResult(
            certified=False,
            solver_status=status_str,
            discovery_ms=round(discovery_ms, 3),
            verify_ms=round((time.perf_counter() - tv0) * 1000.0, 3),
            receipt=receipt,
            rational_witness={},
        )

    # Reconstruct symmetric float matrix from svec
    S_f = np.zeros((n, n), dtype=np.float64)
    for j in range(n):
        for i in range(j + 1):
            val = float(sol.x[_svec_index(i, j)]) / _svec_scale(i, j)
            S_f[i, j] = val
            S_f[j, i] = val

    S_q = rationalize_float_matrix(S_f.tolist(), max_den=max_den, symmetrize=True)
    receipt = verify_ppt_cost_chain_step(S_prev_q, S_q, d_a, d_b, require_plateau=False)
    applied_shift = Fraction(0)
    if not receipt.valid and safety_shift > 0:
        # Exact rational diagonal shift to absorb float64 interior-point rounding on boundary
        S_shifted: QMatrix = [
            [S_q[i][j] + (safety_shift if i == j else Fraction(0)) for j in range(n)]
            for i in range(n)
        ]
        cand = verify_ppt_cost_chain_step(S_prev_q, S_shifted, d_a, d_b, require_plateau=False)
        if cand.valid:
            S_q = S_shifted
            receipt = cand
            applied_shift = safety_shift

    verify_ms = (time.perf_counter() - tv0) * 1000.0
    return DiscoveryResult(
        certified=receipt.valid,
        solver_status=status_str,
        discovery_ms=round(discovery_ms, 3),
        verify_ms=round(verify_ms, 3),
        receipt=receipt,
        rational_witness={
            "applied_shift": frac_to_str(applied_shift),
            "trace_cur": receipt.outputs.get("tr_cur", ""),
            "trace_prev": receipt.outputs.get("tr_prev", ""),
        },
    )


def discover_kossakowski_projection(
    K_noisy_re: np.ndarray,
    K_noisy_im: np.ndarray,
    *,
    max_den: int = 10_000,
    safety_shift: Fraction = Fraction(1, 100_000),
) -> DiscoveryResult:
    """Project a noisy Hermitian Kossakowski matrix onto the exact-Q realified PSD cone
    via Clarabel float64 SDP, rationalize, and certify with `verify_kossakowski_matrix`.
    """
    n = int(K_noisy_re.shape[0])
    # Realified 2n x 2n symmetric matrix variables structured as [[A, -B], [B, A]]
    # Parameterize: A symmetric (n*(n+1)/2 vars), B skew-symmetric (n*(n-1)/2 vars)
    n_a = _svec_dim(n)
    n_b = n * (n - 1) // 2
    n_vars = n_a + n_b
    m_real = _svec_dim(2 * n)

    t0 = time.perf_counter()
    # Objective: min 0.5 * x^T P x + q^T x where ||A - K_re||_F^2 + ||B - K_im||_F^2
    # In svec(A): ||A - K_re||_F^2 = sum (svec(A) - svec(K_re))^2
    # In strict-upper(B): ||B - K_im||_F^2 = 2 * sum_{i<j} (B_ij - K_im_ij)^2
    p_diag = np.concatenate([np.full(n_a, 2.0), np.full(n_b, 4.0)])
    P = sp.diags(p_diag, format="csc")
    q_a = -2.0 * _matrix_to_svec(0.5 * (K_noisy_re + K_noisy_re.T))
    K_im_skew = 0.5 * (K_noisy_im - K_noisy_im.T)
    q_b_list: list[float] = []
    b_pairs: list[tuple[int, int]] = []
    for j in range(n):
        for i in range(j):
            b_pairs.append((i, j))
            q_b_list.append(-4.0 * float(K_im_skew[i, j]))
    q = np.concatenate([q_a, np.array(q_b_list, dtype=np.float64)])

    # Constraint: realify(A, B) = s in PSD(2n) => -M(x) + s = 0
    rows: list[int] = []
    cols: list[int] = []
    vals: list[float] = []
    for j in range(n):
        for i in range(j + 1):
            col = _svec_index(i, j)
            # A_ij is x[col] / svec_scale(i, j), enters both (i,j) and (n+i, n+j) with svec_scale(i,j)
            # so coefficient in svec(realify) is simply 1.0 -> -1.0 in A_mat
            rows.append(_svec_index(i, j))
            cols.append(col)
            vals.append(-1.0)
            rows.append(_svec_index(n + i, n + j))
            cols.append(col)
            vals.append(-1.0)

    for idx_b, (i, j) in enumerate(b_pairs):
        col = n_a + idx_b
        # Upper-right block of realify is -B:
        # entry (i, n + j) = -B_ij -> svec coeff -sqrt(2) -> in A_mat: +sqrt(2)
        # entry (j, n + i) = -B_ji = +B_ij -> svec coeff +sqrt(2) -> in A_mat: -sqrt(2)
        rows.append(_svec_index(i, n + j))
        cols.append(col)
        vals.append(math.sqrt(2.0))
        rows.append(_svec_index(j, n + i))
        cols.append(col)
        vals.append(-math.sqrt(2.0))

    A_mat = sp.csc_matrix((vals, (rows, cols)), shape=(m_real, n_vars))
    b_vec = np.zeros(m_real, dtype=np.float64)
    settings = _clarabel.DefaultSettings()
    settings.verbose = False
    sol = _clarabel.DefaultSolver(
        P, q, A_mat, b_vec, [_clarabel.PSDTriangleConeT(2 * n)], settings
    ).solve()
    discovery_ms = (time.perf_counter() - t0) * 1000.0
    status_str = str(sol.status)

    tv0 = time.perf_counter()
    if not is_clarabel_status_strictly_solved(sol.status) or sol.x is None:
        receipt = CertReceipt(
            schema="entanglecert-receipt-v1",
            pillar="EN5b",
            valid=False,
            reason=f"clarabel_status_rejected: {status_str}",
            inputs={"dim": str(n)},
            outputs={"solver_status": status_str},
        ).with_digest()
        return DiscoveryResult(
            certified=False,
            solver_status=status_str,
            discovery_ms=round(discovery_ms, 3),
            verify_ms=round((time.perf_counter() - tv0) * 1000.0, 3),
            receipt=receipt,
            rational_witness={},
        )

    K_re_f = np.zeros((n, n), dtype=np.float64)
    K_im_f = np.zeros((n, n), dtype=np.float64)
    for j in range(n):
        for i in range(j + 1):
            val = float(sol.x[_svec_index(i, j)]) / _svec_scale(i, j)
            K_re_f[i, j] = val
            K_re_f[j, i] = val
    for idx_b, (i, j) in enumerate(b_pairs):
        val = float(sol.x[n_a + idx_b])
        K_im_f[i, j] = val
        K_im_f[j, i] = -val

    K_re_q = rationalize_float_matrix(K_re_f.tolist(), max_den=max_den, symmetrize=True)
    K_im_q: QMatrix = [[Fraction(0)] * n for _ in range(n)]
    for i, j in b_pairs:
        qij = Fraction(float(K_im_f[i, j])).limit_denominator(max_den)
        K_im_q[i][j] = qij
        K_im_q[j][i] = -qij

    receipt = verify_kossakowski_matrix(K_re_q, K_im_q)
    applied_shift = Fraction(0)
    if not receipt.valid and safety_shift > 0:
        K_re_shifted: QMatrix = [
            [K_re_q[i][j] + (safety_shift if i == j else Fraction(0)) for j in range(n)]
            for i in range(n)
        ]
        cand = verify_kossakowski_matrix(K_re_shifted, K_im_q)
        if cand.valid:
            K_re_q = K_re_shifted
            receipt = cand
            applied_shift = safety_shift

    verify_ms = (time.perf_counter() - tv0) * 1000.0
    return DiscoveryResult(
        certified=receipt.valid,
        solver_status=status_str,
        discovery_ms=round(discovery_ms, 3),
        verify_ms=round(verify_ms, 3),
        receipt=receipt,
        rational_witness={"applied_shift": frac_to_str(applied_shift), "dim": n},
    )


def discover_two_extension_3qubit(
    rho_ab_q: QMatrix,
    *,
    max_den: int = 10_000,
) -> DiscoveryResult:
    """Solve Clarabel float64 SDP for a symmetric 2-extension `omega_ABE >= 0` of `rho_AB`
    (minimizing `-t` s.t. `omega_ABE - t*I >= 0`, `Tr_E(omega) == rho_AB`, `W_BE omega W_BE == omega`),
    rationalize exact `Fraction` entries, and verify via `verify_two_extension_3qubit`.
    """
    n = 8
    m_psd = _svec_dim(n)
    # Variables: x = [svec(omega_ABE) (36), t (1)]
    t0 = time.perf_counter()

    eq_rows: list[int] = []
    eq_cols: list[int] = []
    eq_vals: list[float] = []
    eq_b: list[float] = []
    r_idx = 0

    # 1. Marginal constraints: for 0 <= a <= b < 4: omega[2a, 2b] + omega[2a+1, 2b+1] == rho_AB[a, b]
    for b in range(4):
        for a in range(b + 1):
            for e in (0, 1):
                i, j = 2 * a + e, 2 * b + e
                eq_rows.append(r_idx)
                eq_cols.append(_svec_index(i, j))
                eq_vals.append(1.0 / _svec_scale(i, j))
            eq_b.append(float(rho_ab_q[a][b]))
            r_idx += 1

    # 2. B<->E swap symmetry: omega[i, j] - omega[swap(i), swap(j)] == 0 for distinct upper pairs
    def swap_be(idx: int) -> int:
        return (idx & 4) | ((idx & 1) << 1) | ((idx >> 1) & 1)

    seen_pairs: set[tuple[int, int]] = set()
    for j in range(n):
        for i in range(j + 1):
            si, sj = swap_be(i), swap_be(j)
            if si > sj:
                si, sj = sj, si
            if (i, j) == (si, sj) or (si, sj) in seen_pairs:
                continue
            seen_pairs.add((i, j))
            eq_rows.append(r_idx)
            eq_cols.append(_svec_index(i, j))
            eq_vals.append(1.0 / _svec_scale(i, j))
            eq_rows.append(r_idx)
            eq_cols.append(_svec_index(si, sj))
            eq_vals.append(-1.0 / _svec_scale(si, sj))
            eq_b.append(0.0)
            r_idx += 1

    n_eq = r_idx
    A_eq = sp.csc_matrix((eq_vals, (eq_rows, eq_cols)), shape=(n_eq, m_psd + 1))

    # 3. PSD cone: omega - t*I = s >= 0 => -svec(omega) + svec(I)*t + s = 0
    psd_rows: list[int] = []
    psd_cols: list[int] = []
    psd_vals: list[float] = []
    for k in range(m_psd):
        psd_rows.append(k)
        psd_cols.append(k)
        psd_vals.append(-1.0)
    for d_i in range(n):
        psd_rows.append(_svec_index(d_i, d_i))
        psd_cols.append(m_psd)
        psd_vals.append(1.0)
    A_psd = sp.csc_matrix((psd_vals, (psd_rows, psd_cols)), shape=(m_psd, m_psd + 1))

    A_full = sp.vstack([A_eq, A_psd], format="csc")
    b_full = np.concatenate([np.array(eq_b, dtype=np.float64), np.zeros(m_psd, dtype=np.float64)])
    P = sp.csc_matrix((m_psd + 1, m_psd + 1))
    q = np.zeros(m_psd + 1, dtype=np.float64)
    q[m_psd] = -1.0

    settings = _clarabel.DefaultSettings()
    settings.verbose = False
    sol = _clarabel.DefaultSolver(
        P,
        q,
        A_full,
        b_full,
        [_clarabel.ZeroConeT(n_eq), _clarabel.PSDTriangleConeT(n)],
        settings,
    ).solve()
    discovery_ms = (time.perf_counter() - t0) * 1000.0
    status_str = str(sol.status)

    tv0 = time.perf_counter()
    if not is_clarabel_status_strictly_solved(sol.status) or sol.x is None:
        receipt = CertReceipt(
            schema="entanglecert-receipt-v1",
            pillar="EN3b",
            valid=False,
            reason=f"clarabel_status_rejected: {status_str}",
            inputs={"dim_rho": "4"},
            outputs={"solver_status": status_str},
        ).with_digest()
        return DiscoveryResult(
            certified=False,
            solver_status=status_str,
            discovery_ms=round(discovery_ms, 3),
            verify_ms=round((time.perf_counter() - tv0) * 1000.0, 3),
            receipt=receipt,
            rational_witness={},
        )

    t_margin = float(sol.x[m_psd])
    omega_f = np.zeros((n, n), dtype=np.float64)
    for j in range(n):
        for i in range(j + 1):
            val = float(sol.x[_svec_index(i, j)]) / _svec_scale(i, j)
            omega_f[i, j] = val
            omega_f[j, i] = val

    # Rationalize with exact swap-averaging and exact marginal closure on the (e=1) slice
    omega_q = rationalize_float_matrix(omega_f.tolist(), max_den=max_den, symmetrize=True)
    half = Fraction(1, 2)
    omega_sym: QMatrix = [
        [(omega_q[i][j] + omega_q[swap_be(i)][swap_be(j)]) * half for j in range(n)]
        for i in range(n)
    ]
    # Enforce exact marginal Tr_E(omega) == rho_AB on swap-invariant diagonal/paired entries
    for a in range(4):
        for b in range(a, 4):
            cur = omega_sym[2 * a][2 * b] + omega_sym[2 * a + 1][2 * b + 1]
            diff = rho_ab_q[a][b] - cur
            if diff != 0:
                # Adjust symmetrically on (2a, 2b) and its swap partner if distinct
                i0, j0 = 2 * a, 2 * b
                si0, sj0 = swap_be(i0), swap_be(j0)
                if (i0, j0) == (si0, sj0) or (i0, j0) == (sj0, si0):
                    omega_sym[i0][j0] += diff
                    if i0 != j0:
                        omega_sym[j0][i0] += diff

    receipt = verify_two_extension_3qubit(rho_ab_q, omega_sym)
    verify_ms = (time.perf_counter() - tv0) * 1000.0
    return DiscoveryResult(
        certified=receipt.valid,
        solver_status=status_str,
        discovery_ms=round(discovery_ms, 3),
        verify_ms=round(verify_ms, 3),
        receipt=receipt,
        rational_witness={"clarabel_margin": f"{t_margin:.6e}"},
    )
