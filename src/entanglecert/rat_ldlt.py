"""Zero-float arbitrary-precision exact-Q / Q[i] matrix algebra, Hermitian realification,
partial transpose/trace, and self-checking exact LDL^T PSD / strict-PD verification.

Immune to floating-point eigenvalue tolerance drift and fixed-width int128 pivot overflow.
Implements arXiv:2609.09033 Lemma 1 (Realification): K = K_re + i K_im >= 0 iff
[[K_re, -K_im], [K_im, K_re]] >= 0.
"""

from __future__ import annotations

import math
from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

from entanglecert.ir import SchemaValidationError, parse_exact_rat

QMatrix = list[list[Fraction]]
QVec = list[Fraction]


@dataclass(frozen=True)
class LDLTVerdict:
    is_psd: bool
    is_strict_pd: bool
    pivots: list[Fraction]
    L: QMatrix | None
    counterexample_vec: QVec | None
    counterexample_quad: Fraction | None
    reason: str


def to_q_matrix(mat: Sequence[Sequence[Any]], *, allow_float: bool = False) -> QMatrix:
    """Convert a 2D sequence to an exact square `Fraction` matrix."""
    rows = [list(row) for row in mat]
    n = len(rows)
    if n == 0:
        raise SchemaValidationError("matrix must be non-empty")
    out: QMatrix = []
    for i, row in enumerate(rows):
        if len(row) != n:
            raise SchemaValidationError(
                f"non-square matrix: row {i} has length {len(row)}, expected {n}"
            )
        out.append(
            [
                parse_exact_rat(x, field_name=f"M[{i},{j}]", allow_float=allow_float)
                for j, x in enumerate(row)
            ]
        )
    return out


def rationalize_float_matrix(
    mat: Sequence[Sequence[float]],
    *,
    max_den: int = 10**6,
    symmetrize: bool = False,
) -> QMatrix:
    """Untrusted discovery boundary: convert finite float64 matrix to exact `Fraction`."""
    rows = [list(row) for row in mat]
    n = len(rows)
    if n == 0:
        raise SchemaValidationError("float matrix must be non-empty")
    out: QMatrix = []
    for i, row in enumerate(rows):
        if len(row) != n:
            raise SchemaValidationError(f"non-square float matrix at row {i}")
        qrow: QVec = []
        for j, val in enumerate(row):
            if isinstance(val, bool):
                raise SchemaValidationError(f"boolean entry at ({i},{j})")
            fval = float(val)
            if not math.isfinite(fval):
                raise SchemaValidationError(f"non-finite float entry ({fval}) at ({i},{j})")
            qrow.append(Fraction(fval).limit_denominator(max_den))
        out.append(qrow)
    if symmetrize:
        half = Fraction(1, 2)
        return [[(out[i][j] + out[j][i]) * half for j in range(n)] for i in range(n)]
    return out


def is_symmetric_q(M: QMatrix) -> bool:
    n = len(M)
    return all(len(row) == n for row in M) and all(
        M[i][j] == M[j][i] for i in range(n) for j in range(i + 1, n)
    )


def is_hermitian_q(K_re: QMatrix, K_im: QMatrix) -> bool:
    n = len(K_re)
    if len(K_im) != n or n == 0:
        return False
    if not is_symmetric_q(K_re):
        return False
    if any(len(row) != n for row in K_im):
        return False
    for i in range(n):
        if K_im[i][i] != 0:
            return False
        for j in range(i + 1, n):
            if K_im[i][j] != -K_im[j][i]:
                return False
    return True


def realify_hermitian_q(K_re: QMatrix, K_im: QMatrix) -> QMatrix:
    """Exact realification `[[K_re, -K_im], [K_im, K_re]]` (`2609.09033` Lem. 1)."""
    n = len(K_re)
    out: QMatrix = [[Fraction(0)] * (2 * n) for _ in range(2 * n)]
    for i in range(n):
        for j in range(n):
            out[i][j] = K_re[i][j]
            out[i][n + j] = -K_im[i][j]
            out[n + i][j] = K_im[i][j]
            out[n + i][n + j] = K_re[i][j]
    return out


def trace_q(M: QMatrix) -> Fraction:
    return sum((M[i][i] for i in range(len(M))), Fraction(0))


def quad_form_q(M: QMatrix, v: QVec) -> Fraction:
    n = len(M)
    acc = Fraction(0)
    for i in range(n):
        vi = v[i]
        if vi == 0:
            continue
        row = M[i]
        for j in range(n):
            vj = v[j]
            if vj != 0:
                acc += vi * row[j] * vj
    return acc


def hermitian_quad_form_q(K_re: QMatrix, K_im: QMatrix, x: QVec, y: QVec) -> Fraction:
    """Exact real part of `z^* K z` for `z = x + i y`."""
    n = len(K_re)
    acc = Fraction(0)
    for i in range(n):
        for j in range(n):
            acc += (
                x[i] * K_re[i][j] * x[j]
                + y[i] * K_re[i][j] * y[j]
                + y[i] * K_im[i][j] * x[j]
                - x[i] * K_im[i][j] * y[j]
            )
    return acc


def partial_transpose_q(
    M_re: QMatrix,
    M_im: QMatrix | None,
    d_a: int,
    d_b: int,
    *,
    subsystem: int = 1,
) -> tuple[QMatrix, QMatrix]:
    """Exact partial transpose of a `(d_a * d_b) x (d_a * d_b)` Hermitian matrix."""
    n = d_a * d_b
    if len(M_re) != n:
        raise SchemaValidationError(f"partial_transpose_q: expected {n}x{n}, got {len(M_re)}")
    im = M_im if M_im is not None else [[Fraction(0)] * n for _ in range(n)]
    out_re: QMatrix = [[Fraction(0)] * n for _ in range(n)]
    out_im: QMatrix = [[Fraction(0)] * n for _ in range(n)]
    for a1 in range(d_a):
        for b1 in range(d_b):
            r = a1 * d_b + b1
            for a2 in range(d_a):
                for b2 in range(d_b):
                    c = a2 * d_b + b2
                    if subsystem == 1:
                        sr = a1 * d_b + b2
                        sc = a2 * d_b + b1
                    elif subsystem == 0:
                        sr = a2 * d_b + b1
                        sc = a1 * d_b + b2
                    else:
                        raise SchemaValidationError(f"subsystem must be 0 or 1, got {subsystem}")
                    out_re[r][c] = M_re[sr][sc]
                    out_im[r][c] = im[sr][sc]
    return out_re, out_im


def partial_trace_q(
    M_re: QMatrix,
    M_im: QMatrix | None,
    d_a: int,
    d_b: int,
    *,
    trace_out: int = 1,
) -> tuple[QMatrix, QMatrix]:
    """Exact partial trace of a `(d_a * d_b) x (d_a * d_b)` matrix."""
    n = d_a * d_b
    if len(M_re) != n:
        raise SchemaValidationError(f"partial_trace_q: expected {n}x{n}, got {len(M_re)}")
    im = M_im if M_im is not None else [[Fraction(0)] * n for _ in range(n)]
    if trace_out == 1:
        out_re: QMatrix = [[Fraction(0)] * d_a for _ in range(d_a)]
        out_im: QMatrix = [[Fraction(0)] * d_a for _ in range(d_a)]
        for a1 in range(d_a):
            for a2 in range(d_a):
                s_re = Fraction(0)
                s_im = Fraction(0)
                for b in range(d_b):
                    s_re += M_re[a1 * d_b + b][a2 * d_b + b]
                    s_im += im[a1 * d_b + b][a2 * d_b + b]
                out_re[a1][a2] = s_re
                out_im[a1][a2] = s_im
        return out_re, out_im
    if trace_out == 0:
        out_re = [[Fraction(0)] * d_b for _ in range(d_b)]
        out_im = [[Fraction(0)] * d_b for _ in range(d_b)]
        for b1 in range(d_b):
            for b2 in range(d_b):
                s_re = Fraction(0)
                s_im = Fraction(0)
                for a in range(d_a):
                    s_re += M_re[a * d_b + b1][a * d_b + b2]
                    s_im += im[a * d_b + b1][a * d_b + b2]
                out_re[b1][b2] = s_re
                out_im[b1][b2] = s_im
        return out_re, out_im
    raise SchemaValidationError(f"trace_out must be 0 or 1, got {trace_out}")


def _solve_lt_backsub(L: QMatrix, rhs: QVec, upto: int) -> QVec:
    """Solve `L^T v = rhs` where `L` is unit-lower-triangular up to index `upto`."""
    n = len(L)
    v = list(rhs)
    for i in range(upto, -1, -1):
        s = v[i]
        for j in range(i + 1, n):
            s -= L[j][i] * v[j]
        v[i] = s
    return v


def _check_ldlt_reconstruction(M: QMatrix, L: QMatrix, d: QVec) -> bool:
    """Exact self-check verifying `M == L diag(d) L^T` entrywise."""
    n = len(M)
    for i in range(n):
        for j in range(i + 1):
            acc = Fraction(0)
            for k in range(j + 1):
                if L[i][k] != 0 and L[j][k] != 0 and d[k] != 0:
                    acc += L[i][k] * d[k] * L[j][k]
            if acc != M[i][j]:
                return False
    return True


def ldlt_verify_psd_q(M: QMatrix, *, strict_pd: bool = False) -> LDLTVerdict:
    """Exact arbitrary-precision `Fraction` symmetric `LDL^T` PSD / strict-PD verifier.

    On failure, returns an explicit rational counterexample vector `v` with `v^T M v < 0`
    (or `<= 0` when `strict_pd=True`). On success, self-verifies `L diag(d) L^T == M`.
    """
    n = len(M)
    if n == 0 or not is_symmetric_q(M):
        return LDLTVerdict(
            is_psd=False,
            is_strict_pd=False,
            pivots=[],
            L=None,
            counterexample_vec=None,
            counterexample_quad=None,
            reason="hermitian_or_exact_ldlt_or_finite_fail: matrix is not symmetric",
        )

    A: QMatrix = [list(row) for row in M]
    L: QMatrix = [[Fraction(1) if i == j else Fraction(0) for j in range(n)] for i in range(n)]
    pivots: QVec = [Fraction(0)] * n

    for k in range(n):
        diag = A[k][k]
        if diag < 0:
            rhs = [Fraction(1) if i == k else Fraction(0) for i in range(n)]
            v = _solve_lt_backsub(L, rhs, k)
            qval = quad_form_q(M, v)
            return LDLTVerdict(
                is_psd=False,
                is_strict_pd=False,
                pivots=pivots[:k] + [diag],
                L=None,
                counterexample_vec=v,
                counterexample_quad=qval,
                reason=f"exact_ldlt_negative_pivot_at_{k}: d={diag}, v^T M v={qval}",
            )
        if diag == 0:
            # A PSD matrix with zero Schur-complement diagonal must have zero row/column k
            for j in range(k + 1, n):
                off = A[j][k]
                if off != 0:
                    # 2x2 submatrix [[0, off], [off, A[j][j]]] has det = -off^2 < 0
                    b = A[j][j]
                    t = -(abs(b) + Fraction(1)) / (Fraction(2) * off)
                    rhs = [Fraction(0)] * n
                    rhs[k] = t
                    rhs[j] = Fraction(1)
                    v = _solve_lt_backsub(L, rhs, j)
                    qval = quad_form_q(M, v)
                    return LDLTVerdict(
                        is_psd=False,
                        is_strict_pd=False,
                        pivots=pivots[:k] + [Fraction(0)],
                        L=None,
                        counterexample_vec=v,
                        counterexample_quad=qval,
                        reason=f"exact_ldlt_zero_diag_nonzero_offdiag_at_({k},{j}): v^T M v={qval}",
                    )
            if strict_pd:
                rhs = [Fraction(1) if i == k else Fraction(0) for i in range(n)]
                v = _solve_lt_backsub(L, rhs, k)
                qval = quad_form_q(M, v)
                return LDLTVerdict(
                    is_psd=False,
                    is_strict_pd=False,
                    pivots=pivots[:k] + [Fraction(0)],
                    L=None,
                    counterexample_vec=v,
                    counterexample_quad=qval,
                    reason=f"exact_ldlt_zero_pivot_not_strict_pd_at_{k}",
                )
            pivots[k] = Fraction(0)
            continue

        pivots[k] = diag
        for i in range(k + 1, n):
            lik = A[i][k] / diag
            L[i][k] = lik
        for i in range(k + 1, n):
            lik = L[i][k]
            if lik == 0:
                continue
            for j in range(k + 1, i + 1):
                ljk = L[j][k]
                if ljk != 0:
                    val = A[i][j] - lik * diag * ljk
                    A[i][j] = val
                    A[j][i] = val

    if not _check_ldlt_reconstruction(M, L, pivots):
        return LDLTVerdict(
            is_psd=False,
            is_strict_pd=False,
            pivots=pivots,
            L=None,
            counterexample_vec=None,
            counterexample_quad=None,
            reason="exact_ldlt_reconstruction_mismatch",
        )

    all_strict = all(p > 0 for p in pivots)
    if strict_pd and not all_strict:
        return LDLTVerdict(
            is_psd=True,
            is_strict_pd=False,
            pivots=pivots,
            L=L,
            counterexample_vec=None,
            counterexample_quad=None,
            reason="exact_ldlt_psd_but_not_strict_pd",
        )

    return LDLTVerdict(
        is_psd=True,
        is_strict_pd=all_strict,
        pivots=pivots,
        L=L,
        counterexample_vec=None,
        counterexample_quad=None,
        reason="ok",
    )


def verify_hermitian_psd_q(
    K_re: QMatrix,
    K_im: QMatrix | None = None,
    *,
    strict_pd: bool = False,
) -> LDLTVerdict:
    """Certify Hermitian PSD / strict-PD via exact realification + exact `LDL^T`."""
    n = len(K_re)
    im = K_im if K_im is not None else [[Fraction(0)] * n for _ in range(n)]
    if not is_hermitian_q(K_re, im):
        return LDLTVerdict(
            is_psd=False,
            is_strict_pd=False,
            pivots=[],
            L=None,
            counterexample_vec=None,
            counterexample_quad=None,
            reason="hermitian_or_exact_ldlt_or_finite_fail: matrix is not Hermitian",
        )
    if all(im[i][j] == 0 for i in range(n) for j in range(n)):
        return ldlt_verify_psd_q(K_re, strict_pd=strict_pd)
    realified = realify_hermitian_q(K_re, im)
    return ldlt_verify_psd_q(realified, strict_pd=strict_pd)
