from __future__ import annotations

import itertools
import math
from dataclasses import dataclass
from functools import reduce
from typing import Iterable, Sequence

import sympy as sp

from .frameio import ExactFrame


@dataclass(frozen=True)
class HermitianCoordinates:
    d: int
    symbols: tuple[sp.Symbol, ...]
    names: tuple[str, ...]
    matrix: sp.Matrix
    x_index: dict[tuple[int, int], int]
    y_index: dict[tuple[int, int], int]


def hermitian_coordinates(d: int) -> HermitianCoordinates:
    """
    Coordinate order:
      x11,x12,...,x1d,x22,...,xdd,y12,y13,...,y(d-1)d.
    For i<j, Q_ij = xij + I*yij and Q_ji = xij - I*yij.
    """
    x_pairs = [(i, j) for i in range(d) for j in range(i, d)]
    y_pairs = [(i, j) for i in range(d) for j in range(i + 1, d)]
    names = [f"x{i+1}{j+1}" for i, j in x_pairs] + [f"y{i+1}{j+1}" for i, j in y_pairs]
    symbols = sp.symbols(" ".join(names), real=True)
    if len(names) == 1:
        symbols = (symbols,)  # pragma: no cover
    symbols = tuple(symbols)

    x_index = {pair: idx for idx, pair in enumerate(x_pairs)}
    y_index = {pair: len(x_pairs) + idx for idx, pair in enumerate(y_pairs)}

    Q = sp.zeros(d, d)
    for i in range(d):
        Q[i, i] = symbols[x_index[(i, i)]]
    for i, j in y_pairs:
        x = symbols[x_index[(i, j)]]
        y = symbols[y_index[(i, j)]]
        Q[i, j] = x + sp.I * y
        Q[j, i] = x - sp.I * y

    return HermitianCoordinates(d, symbols, tuple(names), Q, x_index, y_index)


def exact_frame_matrix(frame: ExactFrame) -> sp.Matrix:
    """Return A=[a_1 ... a_m] with shape d-by-m; vectors are columns."""
    if frame.m == 0:  # pragma: no cover - loader forbids empty frames
        return sp.zeros(frame.d, 0)
    return sp.Matrix.hstack(*(sp.Matrix(column) for column in frame.vectors))


def exact_frame_rank(frame: ExactFrame) -> int:
    return int(exact_frame_matrix(frame).rank())


def measurement_matrix(frame: ExactFrame, coords: HermitianCoordinates | None = None) -> sp.Matrix:
    """
    Exact real matrix A such that A*q = (phi_k^* Q(q) phi_k)_k.
    """
    if coords is None:
        coords = hermitian_coordinates(frame.d)
    rows: list[list[sp.Expr]] = []
    for phi in frame.vectors:
        expr = 0
        for i in range(frame.d):
            expr += sp.conjugate(phi[i]) * coords.matrix[i, i] * phi[i]
            for j in range(i + 1, frame.d):
                expr += sp.conjugate(phi[i]) * coords.matrix[i, j] * phi[j]
                expr += sp.conjugate(phi[j]) * coords.matrix[j, i] * phi[i]
        expr = sp.expand_complex(sp.expand(expr))
        imag = sp.simplify(sp.im(expr))
        if imag != 0:
            raise ArithmeticError(f"measurement polynomial unexpectedly has imaginary part {imag}")
        expr = sp.expand(sp.re(expr))
        p = sp.Poly(expr, *coords.symbols, domain=sp.QQ)
        rows.append([p.coeff_monomial(s) for s in coords.symbols])
    return sp.Matrix(rows)


def integer_primitive_poly(expr: sp.Expr, variables: Sequence[sp.Symbol]) -> sp.Poly:
    """Clear denominators and divide integer content; choose positive leading coefficient."""
    p = sp.Poly(sp.expand(expr), *variables, domain=sp.QQ)
    _, q = p.clear_denoms(convert=True)
    _, q = q.primitive()
    if q.is_zero:
        return q
    if q.LC() < 0:
        q = -q
    return q


def poly_to_solver_string(poly: sp.Poly) -> str:
    """Deterministic expanded syntax accepted by msolve and Macaulay2."""
    if poly.is_zero:
        return "0"
    variables = [str(v) for v in poly.gens]
    parts: list[str] = []
    for monom, coeff in poly.terms():
        coeff = sp.Rational(coeff)
        factors: list[str] = []
        for name, exponent in zip(variables, monom):
            if exponent == 1:
                factors.append(name)
            elif exponent > 1:
                factors.append(f"{name}^{exponent}")
        monomial = "*".join(factors)
        abs_coeff = abs(coeff)
        if abs_coeff.q == 1:
            coeff_text = str(abs_coeff.p)
        else:
            coeff_text = f"{abs_coeff.p}/{abs_coeff.q}"
        if monomial:
            body = monomial if abs_coeff == 1 else f"{coeff_text}*{monomial}"
        else:
            body = coeff_text
        sign = "-" if coeff < 0 else "+"
        if not parts:
            parts.append(body if sign == "+" else f"-{body}")
        else:
            parts.append(f"{sign}{body}")
    return "".join(parts)


def determinantal_degree_square_rank_at_most_two(d: int) -> int:
    """Degree of the projective variety of dxd complex matrices of rank <=2."""
    if d < 2:
        return 1
    value = sp.Rational(1)
    for i in range(d - 2):
        value *= sp.Rational(math.factorial(d + i) * math.factorial(i),
                             math.factorial(2 + i) * math.factorial(d - 2 + i))
    if value.q != 1:  # pragma: no cover - formula is integral
        raise ArithmeticError(f"degree formula did not simplify to an integer: {value}")
    return int(value)


def all_three_by_three_minors(Q: sp.Matrix) -> list[sp.Expr]:
    d = Q.rows
    if d < 3:
        return []
    subsets = list(itertools.combinations(range(d), 3))
    return [sp.expand(Q.extract(rows, cols).det()) for rows in subsets for cols in subsets]


def chart_rank_equations(
    coords: HermitianCoordinates,
    pair: tuple[int, int],
) -> tuple[list[sp.Expr], sp.Expr]:
    """
    Return exactly (d-2)^2 real cubic equations for the rank-2 chart and det(Q_RR).

    Let R be the chosen two indices and S its complement. On det(Q_RR) != 0,
    rank(Q) <= 2 iff all bordering 3x3 minors
      det Q[R union {a}, R union {b}] = 0, a,b in S.
    The resulting matrix of minors is Hermitian. We keep each diagonal entry, and the
    real and imaginary parts of each upper-triangular off-diagonal entry.
    """
    r0, r1 = pair
    if not (0 <= r0 < r1 < coords.d):
        raise ValueError(f"invalid chart pair {pair}")
    R = [r0, r1]
    S = [i for i in range(coords.d) if i not in R]
    B = coords.matrix.extract(R, R)
    det_b = sp.expand(B.det())

    equations: list[sp.Expr] = []
    for ia, a in enumerate(S):
        rows = R + [a]
        for ib in range(ia, len(S)):
            b = S[ib]
            cols = R + [b]
            minor = sp.expand(coords.matrix.extract(rows, cols).det())
            real, imag = sp.expand_complex(minor).as_real_imag()
            real = sp.expand(real)
            imag = sp.expand(imag)
            if a == b:
                if sp.simplify(imag) != 0:
                    raise ArithmeticError("principal bordering minor should be real")
                equations.append(real)
            else:
                equations.append(real)
                equations.append(imag)

    expected = (coords.d - 2) ** 2
    if len(equations) != expected:
        raise ArithmeticError(f"generated {len(equations)} chart equations, expected {expected}")
    return equations, det_b



def integer_kernel_basis_matrix(A: sp.Matrix, *, lll_reduce: bool = True) -> sp.Matrix:
    """
    Return an integer matrix N whose columns form a Q-basis of ker(A).

    Each rational nullspace vector is cleared of denominators and made primitive.
    When possible, an exact LLL reduction is then applied to the row lattice of N^T
    to shorten coefficients without changing the Q-span.
    """
    basis = A.nullspace()
    if not basis:
        return sp.zeros(A.cols, 0)

    columns: list[sp.Matrix] = []
    for v in basis:
        denoms = [int(sp.denom(x)) for x in v]
        scale = int(sp.ilcm(*denoms)) if denoms else 1
        w = sp.Matrix([int(sp.Integer(scale * x)) for x in v])
        content = 0
        for x in w:
            content = math.gcd(content, abs(int(x)))
        if content > 1:
            w = w.applyfunc(lambda x: int(x) // content)
        first_nonzero = next((int(x) for x in w if x != 0), 1)
        if first_nonzero < 0:
            w = -w
        columns.append(w)

    N = sp.Matrix.hstack(*columns)
    if lll_reduce and N.cols > 1:
        try:
            reduced_rows = N.T.lll()
            candidate = reduced_rows.T
            if candidate.rank() == N.cols and A * candidate == sp.zeros(A.rows, N.cols):
                N = candidate
        except Exception:
            # LLL is an optimization only; the primitive integer basis is already exact.
            pass
    return N

def exact_kernel_basis(A: sp.Matrix) -> list[sp.Matrix]:
    """Exact rational basis vectors for ker(A)."""
    return [sp.Matrix(v) for v in A.nullspace()]


def lcm_denominators_matrix(M: sp.Matrix) -> int:
    dens = [sp.denom(x) for x in M]
    return int(sp.ilcm(*[int(d) for d in dens])) if dens else 1
