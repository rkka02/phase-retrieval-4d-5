#!/usr/bin/env python3
"""Exact verifier for the corrected character-zero lifting package.

All core calculations are over QQ:
  * moving-line first-jet interpolation matrix and its one-dimensional kernel;
  * lower Wronski target E(x), squarefreeness, real/conjugate root orbit type;
  * two independent character computations (subset formula and Murnaghan--Nakayama);
  * exact Gr(2,4) Wronski-fibre discriminant and regular-value test;
  * matching-pair lemma and root-budget bookkeeping;
  * rational half-turn line parametrisation identities.

The script ships three d=7 regression examples:
  natural_d7             : the bundle's moved-point geometry; target type 1^4;
  chi0_nonempty_d7       : type (2,1,1), chi=0, but two real lower points;
  chi0_empty_d7          : type (2,1,1), chi=0, and no real lower point.

Usage:
    python3 verify_character_zero_lifting.py
    python3 verify_character_zero_lifting.py --config examples/d7_chi0_empty.json
    python3 verify_character_zero_lifting.py --out audit.json
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import sys
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
from typing import Any, Iterable, Iterator, Sequence

try:
    import sympy as sp
except ImportError as exc:  # pragma: no cover
    raise SystemExit("sympy is required for this exact verifier") from exc

X = sp.Symbol("x")
Z = sp.Symbol("z")
EPS = sp.Symbol("eps")
RHO = sp.Symbol("rho")


def q(value: Any) -> sp.Rational:
    """Parse integers / Fraction / rational strings exactly."""
    if isinstance(value, sp.Rational):
        return value
    if isinstance(value, Fraction):
        return sp.Rational(value.numerator, value.denominator)
    if isinstance(value, int):
        return sp.Rational(value)
    if isinstance(value, str):
        value = value.strip()
        if "/" in value:
            a, b = value.split("/", 1)
            return sp.Rational(int(a), int(b))
        return sp.Rational(int(value))
    raise TypeError(f"unsupported rational value: {value!r}")


def qstr(value: Any) -> str:
    value = sp.Rational(value)
    return str(value.p) if value.q == 1 else f"{value.p}/{value.q}"


def poly_coeffs_ascending(poly: sp.Poly, degree: int | None = None) -> list[str]:
    degree = poly.degree() if degree is None else degree
    return [qstr(poly.nth(i)) for i in range(degree + 1)]


def primitive_monic(poly: sp.Poly) -> sp.Poly:
    if poly.is_zero:
        return poly
    return sp.Poly(sp.cancel(poly.as_expr() / poly.LC()), X, domain=sp.QQ)


def partitions(total: int, max_part: int | None = None) -> Iterator[tuple[int, ...]]:
    if total == 0:
        yield ()
        return
    if max_part is None:
        max_part = total
    for first in range(min(total, max_part), 0, -1):
        for rest in partitions(total - first, first):
            yield (first,) + rest


def catalan(n: int) -> int:
    return math.comb(2 * n, n) // (n + 1)


def chi_two_row_subset(n: int, mu: Sequence[int]) -> int:
    """chi^(n,n)(mu) via fixed-subset permutation characters."""
    mu = tuple(int(v) for v in mu)
    if sum(mu) != 2 * n:
        raise ValueError((n, mu, sum(mu)))
    coeff = [0] * (2 * n + 1)
    coeff[0] = 1
    for part in mu:
        for k in range(2 * n - part, -1, -1):
            coeff[k + part] += coeff[k]
    return coeff[n] - coeff[n - 1]


def subpartitions_with_size(lam: tuple[int, ...], target_size: int) -> Iterator[tuple[int, ...]]:
    """Generate partitions nu contained in lam with |nu|=target_size."""
    rows = len(lam)

    def rec(i: int, prev: int, remaining: int, acc: list[int]) -> Iterator[tuple[int, ...]]:
        if i == rows:
            if remaining == 0:
                out = tuple(acc)
                while out and out[-1] == 0:
                    out = out[:-1]
                yield out
            return
        max_here = min(lam[i], prev, remaining)
        for val in range(max_here, -1, -1):
            acc.append(val)
            yield from rec(i + 1, val, remaining - val, acc)
            acc.pop()

    yield from rec(0, 10**9, target_size, [])


def skew_cells(lam: tuple[int, ...], nu: tuple[int, ...]) -> set[tuple[int, int]]:
    m = max(len(lam), len(nu))
    lam2 = lam + (0,) * (m - len(lam))
    nu2 = nu + (0,) * (m - len(nu))
    return {(i, j) for i in range(m) for j in range(nu2[i] + 1, lam2[i] + 1)}


def is_border_strip(cells: set[tuple[int, int]]) -> tuple[bool, int]:
    if not cells:
        return False, 0
    # Edge connected.
    seen = {next(iter(cells))}
    stack = list(seen)
    while stack:
        i, j = stack.pop()
        for nb in ((i - 1, j), (i + 1, j), (i, j - 1), (i, j + 1)):
            if nb in cells and nb not in seen:
                seen.add(nb)
                stack.append(nb)
    if seen != cells:
        return False, 0
    # No 2x2 square.
    for i, j in cells:
        if {(i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1)} <= cells:
            return False, 0
    height = len({i for i, _ in cells}) - 1
    return True, height


@lru_cache(maxsize=None)
def mn_character(lam: tuple[int, ...], mu: tuple[int, ...]) -> int:
    """Murnaghan--Nakayama character, independent of the subset formula."""
    lam = tuple(v for v in lam if v)
    mu = tuple(v for v in mu if v)
    if not mu:
        return int(sum(lam) == 0)
    if sum(lam) != sum(mu):
        return 0
    r = mu[0]
    target = sum(lam) - r
    total = 0
    for nu in subpartitions_with_size(lam, target):
        cells = skew_cells(lam, nu)
        ok, height = is_border_strip(cells)
        if ok:
            total += (-1) ** height * mn_character(nu, mu[1:])
    return total


def chi_two_row_mn(n: int, mu: Sequence[int]) -> int:
    mu = tuple(sorted((int(v) for v in mu), reverse=True))
    return mn_character((n, n), mu)


@dataclass(frozen=True)
class SplitDatum:
    d: int
    samples: tuple[sp.Rational, ...]
    slopes: tuple[sp.Rational, ...]
    name: str = "unnamed"

    @property
    def n(self) -> int:
        if self.d % 2 != 1:
            raise ValueError("half-turn lower Wronski dictionary here requires odd d")
        return (self.d - 3) // 2

    @property
    def expected_measurements(self) -> int:
        return 2 * self.d - 4

    def validate(self) -> None:
        if self.d < 5 or self.d % 2 != 1:
            raise ValueError(f"d must be odd and >=5, got {self.d}")
        if len(self.samples) != self.expected_measurements:
            raise ValueError(
                f"need 2d-4={self.expected_measurements} samples, got {len(self.samples)}"
            )
        if len(self.slopes) != len(self.samples):
            raise ValueError("samples/slopes length mismatch")
        if any(s == 0 for s in self.samples):
            raise ValueError("all moving-line samples must be nonzero")


def parse_split_config(obj: dict[str, Any]) -> SplitDatum:
    d = int(obj["d"])
    name = str(obj.get("name", "config"))
    samples: list[sp.Rational] = []
    slopes: list[sp.Rational] = []
    if "blocks" in obj:
        for block in obj["blocks"]:
            rho = q(block["rho"])
            for s in block["samples"]:
                samples.append(q(s))
                slopes.append(rho)
    else:
        samples = [q(v) for v in obj["samples"]]
        slopes = [q(v) for v in obj["slopes"]]
    datum = SplitDatum(d=d, samples=tuple(samples), slopes=tuple(slopes), name=name)
    datum.validate()
    return datum


def interpolation_matrix(data: SplitDatum) -> sp.Matrix:
    """Matrix for C(s^2)+2*rho*s*E(s^2)=0."""
    data.validate()
    cdeg = data.d - 2
    edeg = data.d - 3
    rows: list[list[sp.Rational]] = []
    for s, rho in zip(data.samples, data.slopes):
        xx = s * s
        rows.append(
            [xx**k for k in range(cdeg + 1)]
            + [2 * rho * s * xx**k for k in range(edeg + 1)]
        )
    return sp.Matrix(rows)


def base_forcing_matrix(data: SplitDatum) -> sp.Matrix:
    """Evaluation on odd half-turn polynomials t R(t^2), deg R <= d-2."""
    return sp.Matrix(
        [[s * (s * s) ** k for k in range(data.d - 1)] for s in data.samples]
    )


def qwronski_expr(u: Sequence[sp.Expr], v: Sequence[sp.Expr], c: sp.Expr, t: sp.Symbol) -> sp.Expr:
    """Normalized q-Wronskian in 0-based coefficient indexing."""
    out = sp.Integer(0)
    for i in range(len(u)):
        for j in range(i + 1, len(v)):
            out += sp.chebyshevu(j - i - 1, c) * (u[i] * v[j] - u[j] * v[i]) * t ** (i + j)
    return sp.expand(out)


def verify_combined_first_jet_identity() -> dict[str, int]:
    """Exact coefficientwise checks of the split first-jet formula.

    For U=P(t^2)+delta*t*A(t^2), V=Q(t^2)+delta*t*B(t^2),
      d_delta W_hat|_(c,delta)=(0,0) = t (P(-x)B(-x)-A(-x)Q(-x)),
      d_c     W_hat|_(c,delta)=(0,0) = 2 t^2 Wr(P,Q)(-t^2).
    We check deterministic generic integer data for e=3,...,7.
    """
    t, delta = sp.symbols("t delta")
    checked = 0
    basis_checked = 0
    for e in range(3, 8):
        # Deterministic non-symmetric coefficients; no probabilistic arithmetic.
        p = [sp.Integer((k + 1) * (e + 1) - 3) for k in range(e)]
        qv = [sp.Integer((k + 2) * (e + 2) + (-1) ** k) for k in range(e)]
        a = [sp.Integer((k + 1) ** 2 + e) for k in range(e - 1)]
        b = [sp.Integer(2 * k * k + 3 * k + e + 1) for k in range(e - 1)]
        high_u = [sp.Integer(0)] * (2 * e - 1)
        high_v = [sp.Integer(0)] * (2 * e - 1)
        for k in range(e):
            high_u[2 * k] = p[k]
            high_v[2 * k] = qv[k]
        for k in range(e - 1):
            high_u[2 * k + 1] = delta * a[k]
            high_v[2 * k + 1] = delta * b[k]
        w = qwronski_expr(high_u, high_v, RHO, t)
        normal = sp.expand(sp.diff(w, delta).subs({delta: 0, RHO: 0}))
        angle = sp.expand(sp.diff(w, RHO).subs({delta: 0, RHO: 0}))

        xexpr = t * t
        p_minus = sum(p[k] * (-xexpr) ** k for k in range(e))
        q_minus = sum(qv[k] * (-xexpr) ** k for k in range(e))
        a_minus = sum(a[k] * (-xexpr) ** k for k in range(e - 1))
        b_minus = sum(b[k] * (-xexpr) ** k for k in range(e - 1))
        want_normal = sp.expand(t * (p_minus * b_minus - a_minus * q_minus))

        y = sp.Symbol("y")
        P = sum(p[k] * y**k for k in range(e))
        Q = sum(qv[k] * y**k for k in range(e))
        wr = sp.expand(P * sp.diff(Q, y) - sp.diff(P, y) * Q)
        want_angle = sp.expand(2 * t**2 * wr.subs(y, -t**2))
        if sp.expand(normal - want_normal) != 0:
            raise AssertionError(f"normal first-jet identity failed at e={e}")
        if sp.expand(angle - want_angle) != 0:
            raise AssertionError(f"angle first-jet identity failed at e={e}")

        # Basis covariance: [P Q] and [A B] transform by the same GL_2 matrix.
        # Both C and Wr must scale by det(g).
        det_g = sp.Integer(5)  # g=[[2,1],[1,3]]
        Pt, Qt = 2 * P + Q, P + 3 * Q
        At = 2 * sum(a[k] * y**k for k in range(e - 1)) + sum(b[k] * y**k for k in range(e - 1))
        Bt = sum(a[k] * y**k for k in range(e - 1)) + 3 * sum(b[k] * y**k for k in range(e - 1))
        C0 = sp.expand(P.subs(y, -y) * sum(b[k] * (-y)**k for k in range(e - 1))
                       - sum(a[k] * (-y)**k for k in range(e - 1)) * Q.subs(y, -y))
        Ct = sp.expand(Pt.subs(y, -y) * Bt.subs(y, -y) - At.subs(y, -y) * Qt.subs(y, -y))
        Wt = sp.expand(Pt * sp.diff(Qt, y) - sp.diff(Pt, y) * Qt)
        if sp.expand(Ct - det_g * C0) != 0 or sp.expand(Wt - det_g * wr) != 0:
            raise AssertionError(f"basis covariance failed at e={e}")
        basis_checked += 1
        checked += 1
    return {
        "e_min": 3,
        "e_max": 7,
        "instances_checked": checked,
        "basis_invariance_checks": basis_checked,
    }


def kernel_target_sympy(data: SplitDatum) -> tuple[sp.Matrix, sp.Poly, sp.Poly]:
    matrix = interpolation_matrix(data)
    null = matrix.nullspace()
    if len(null) != 1:
        raise AssertionError(
            f"{data.name}: interpolation kernel dimension is {len(null)}, expected 1; rank={matrix.rank()}"
        )
    v = null[0]
    cdeg = data.d - 2
    edeg = data.d - 3
    c_expr = sum(v[k] * X**k for k in range(cdeg + 1))
    e_expr = sum(v[cdeg + 1 + k] * X**k for k in range(edeg + 1))
    e_poly = sp.Poly(e_expr, X, domain=sp.QQ)
    if e_poly.is_zero or e_poly.degree() != edeg:
        raise AssertionError(f"{data.name}: E component is zero or has wrong degree: {e_poly}")
    scale = e_poly.LC()
    c_poly = sp.Poly(sp.cancel(c_expr / scale), X, domain=sp.QQ)
    e_poly = sp.Poly(sp.cancel(e_expr / scale), X, domain=sp.QQ)
    assert matrix * sp.Matrix(
        [c_poly.nth(k) for k in range(cdeg + 1)]
        + [e_poly.nth(k) for k in range(edeg + 1)]
    ) == sp.zeros(data.expected_measurements, 1)
    return matrix, c_poly, e_poly


def fraction_rref_rank_and_null(matrix: sp.Matrix) -> tuple[int, list[Fraction]]:
    """Independent Fraction Gaussian elimination for an m x (m+1) matrix."""
    a: list[list[Fraction]] = [
        [Fraction(int(sp.Rational(v).p), int(sp.Rational(v).q)) for v in matrix.row(i)]
        for i in range(matrix.rows)
    ]
    rows, cols = len(a), len(a[0])
    pivot_cols: list[int] = []
    r = 0
    for c in range(cols):
        pivot = next((i for i in range(r, rows) if a[i][c] != 0), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        pv = a[r][c]
        a[r] = [v / pv for v in a[r]]
        for i in range(rows):
            if i != r and a[i][c] != 0:
                factor = a[i][c]
                a[i] = [a[i][j] - factor * a[r][j] for j in range(cols)]
        pivot_cols.append(c)
        r += 1
        if r == rows:
            break
    rank = r
    free = [c for c in range(cols) if c not in pivot_cols]
    if len(free) != 1:
        raise AssertionError(f"independent elimination: expected one free column, got {free}")
    f = free[0]
    v = [Fraction(0) for _ in range(cols)]
    v[f] = Fraction(1)
    for i, pc in enumerate(pivot_cols):
        v[pc] = -a[i][f]
    # Verify exactly.
    for row in matrix.tolist():
        total = sum(
            Fraction(int(sp.Rational(x).p), int(sp.Rational(x).q)) * y
            for x, y in zip(row, v)
        )
        if total != 0:
            raise AssertionError("Fraction null-vector verification failed")
    return rank, v


def compare_kernel_engines(data: SplitDatum, matrix: sp.Matrix, c_poly: sp.Poly, e_poly: sp.Poly) -> None:
    rank, v = fraction_rref_rank_and_null(matrix)
    if rank != data.expected_measurements:
        raise AssertionError((rank, data.expected_measurements))
    cdeg, edeg = data.d - 2, data.d - 3
    e_lc = v[cdeg + 1 + edeg]
    if e_lc == 0:
        raise AssertionError("independent null vector has zero E leading coefficient")
    v = [x / e_lc for x in v]
    expected = [
        Fraction(int(c_poly.nth(k).p), int(c_poly.nth(k).q)) for k in range(cdeg + 1)
    ] + [
        Fraction(int(e_poly.nth(k).p), int(e_poly.nth(k).q)) for k in range(edeg + 1)
    ]
    if v != expected:
        raise AssertionError(f"kernel engines disagree\nFraction={v}\nSymPy={expected}")


def squarefree_root_type(e_poly: sp.Poly) -> tuple[tuple[int, ...], int, int]:
    if sp.gcd(e_poly, e_poly.diff()).degree() != 0:
        raise AssertionError(f"target is not squarefree: {sp.factor(e_poly.as_expr())}")
    n_real = int(e_poly.count_roots(-sp.oo, sp.oo))
    if (e_poly.degree() - n_real) % 2:
        raise AssertionError("non-real root count is odd")
    n_pairs = (e_poly.degree() - n_real) // 2
    mu = tuple([2] * n_pairs + [1] * n_real)
    return mu, n_real, n_pairs


def matching_pair_forced_roots(
    data: SplitDatum, c_poly: sp.Poly, e_poly: sp.Poly
) -> list[dict[str, str]]:
    """Check the exact lemma for pairs +s,-s with rho_+ + rho_- != 0."""
    by_sample: dict[sp.Rational, list[sp.Rational]] = {}
    for s, rho in zip(data.samples, data.slopes):
        by_sample.setdefault(s, []).append(rho)
    checks: list[dict[str, str]] = []
    positives = sorted({abs(s) for s in data.samples if s != 0})
    for a in positives:
        if a in by_sample and -a in by_sample:
            for rp in by_sample[a]:
                for rm in by_sample[-a]:
                    if rp + rm != 0:
                        eval_e = sp.cancel(e_poly.eval(a * a))
                        eval_c = sp.cancel(c_poly.eval(a * a))
                        checks.append(
                            {
                                "s": qstr(a),
                                "rho_plus": qstr(rp),
                                "rho_minus": qstr(rm),
                                "E(s^2)": qstr(eval_e),
                                "C(s^2)": qstr(eval_c),
                            }
                        )
                        if eval_e != 0 or eval_c != 0:
                            raise AssertionError(
                                f"matching-pair lemma failed at s={a}, slopes={rp},{rm}, C={c_poly}, E={e_poly}"
                            )
    return checks


def gr24_fibre_discriminant(e_poly: sp.Poly) -> sp.Rational:
    """Exact discriminant of a Gr(2,4) Wronski fibre.

    For E=e0+e1*x+...+e4*x^4, the fibre is the quadratic
      -3 z^2 + e2 z + e0*e4 - e1*e3/4 = 0,
    hence Delta_W=e2^2+12*e0*e4-3*e1*e3.
    """
    if e_poly.degree() != 4:
        raise ValueError("Gr(2,4) formula requires degree-4 target")
    e = [sp.Rational(e_poly.nth(i)) for i in range(5)]
    e0, e1, e2, e3, e4 = e
    formula = sp.factor(e2**2 + 12 * e0 * e4 - 3 * e1 * e3)
    quadratic = -3 * Z**2 + e2 * Z + e0 * e4 - e1 * e3 / 4
    independent = sp.factor(sp.discriminant(quadratic, Z))
    if formula != independent:
        raise AssertionError((formula, independent))
    return sp.Rational(formula)


def verify_gr24_plucker_identity() -> None:
    """Symbolically rederive the quadratic from Wronski coefficients and Plücker relation."""
    e0, e1, e2, e3, e4, z = sp.symbols("e0 e1 e2 e3 e4 z")
    p01 = e0
    p02 = e1 / 2
    p03 = z
    p12 = e2 - 3 * z
    p13 = e3 / 2
    p23 = e4
    plucker = sp.expand(p01 * p23 - p02 * p13 + p03 * p12)
    expected = sp.expand(-3 * z**2 + e2 * z + e0 * e4 - e1 * e3 / 4)
    if sp.expand(plucker - expected) != 0:
        raise AssertionError("Plücker elimination identity failed")


def verify_rational_half_turn_family() -> None:
    """Check |zeta_rho(eps)|=1 and d/d eps Re zeta|_0=rho exactly."""
    u = RHO * EPS / 2
    re = sp.cancel(2 * u / (1 + u**2))
    im = sp.cancel((1 - u**2) / (1 + u**2))
    if sp.factor(re**2 + im**2 - 1) != 0:
        raise AssertionError("unit-circle identity failed")
    if sp.diff(re, EPS).subs(EPS, 0) != RHO:
        raise AssertionError("half-turn slope identity failed")
    if im.subs(EPS, 0) != 1 or re.subs(EPS, 0) != 0:
        raise AssertionError("half-turn limit failed")


def root_budget_states(d: int, defect: int) -> list[dict[str, int]]:
    states: list[dict[str, int]] = []
    for a in range(defect // 2 + 1):
        for b in range(defect + 1):
            if 2 * a + b <= defect:
                child_d = d - a - b
                states.append(
                    {
                        "a": a,
                        "b": b,
                        "cost": 2 * a + b,
                        "child_d": child_d,
                        "weight_drop": a + b,
                    }
                )
    return states


def canonical_realisation_check() -> dict[str, Any]:
    """Exact inverse dictionary test in d=7 with distinct positive samples.

    E has type (2,1,1); C=1 is coprime to E.  The prescribed slopes force
    (C,E) to be the unique interpolation kernel by the 2N+2-root argument.
    """
    d = 7
    e_poly = sp.Poly((X - 1) * (X - 2) * (X**2 + X + 1), X, domain=sp.QQ)
    c_poly = sp.Poly(1, X, domain=sp.QQ)
    # Need 2d-4=10 distinct positive s, avoiding E(s^2)=0.
    samples = tuple(sp.Rational(k) for k in range(3, 13))
    slopes = tuple(
        sp.cancel(-c_poly.eval(s * s) / (2 * s * e_poly.eval(s * s))) for s in samples
    )
    data = SplitDatum(d=d, samples=samples, slopes=slopes, name="canonical_inverse_dictionary")
    matrix, c_out, e_out = kernel_target_sympy(data)
    compare_kernel_engines(data, matrix, c_out, e_out)
    if c_out != c_poly or e_out != primitive_monic(e_poly):
        raise AssertionError((c_out, e_out, c_poly, e_poly))
    return {
        "samples": [qstr(v) for v in samples],
        "slopes": [qstr(v) for v in slopes],
        "E_factor": str(sp.factor(e_out.as_expr())),
    }


DEFAULT_EXAMPLES: tuple[dict[str, Any], ...] = (
    {
        "name": "natural_d7_bundle_geometry",
        "d": 7,
        "blocks": [
            {"rho": "1", "samples": [-6, -5, -4, -3, -2, -1, 1, 3, 4]},
            {"rho": "2", "samples": [2]},
        ],
        "expected_E": ["576", "-820", "273", "-30", "1"],
        "expected_mu": [1, 1, 1, 1],
        "expected_chi": 2,
        "expected_gr24_discriminant": "7641",
    },
    {
        "name": "chi0_nonempty_d7",
        "d": 7,
        "blocks": [
            {"rho": "1", "samples": [7, -4, 8, -1, -2, 6, -5, 1, -3]},
            {"rho": "2", "samples": [3]},
        ],
        "expected_E": ["31176/5", "-36944/5", "6069/5", "-306/5", "1"],
        "expected_mu": [2, 1, 1],
        "expected_chi": 0,
        "expected_gr24_discriminant": "4788729/25",
    },
    {
        "name": "chi0_empty_d7",
        "d": 7,
        "blocks": [
            {"rho": "1", "samples": [-1, 7, 3, -8, 1, -7, 5, -2, -6]},
            {"rho": "2", "samples": [4]},
        ],
        "expected_E": ["43316", "-46405", "3183", "-95", "1"],
        "expected_mu": [2, 1, 1],
        "expected_chi": 0,
        "expected_gr24_discriminant": "-2574144",
    },
)


def audit_one(config: dict[str, Any]) -> dict[str, Any]:
    data = parse_split_config(config)
    matrix, c_poly, e_poly = kernel_target_sympy(data)
    compare_kernel_engines(data, matrix, c_poly, e_poly)
    mu, n_real, n_pairs = squarefree_root_type(e_poly)
    n = data.n
    chi_a = chi_two_row_subset(n, mu)
    chi_b = chi_two_row_mn(n, mu)
    if chi_a != chi_b:
        raise AssertionError(f"character engines disagree: {chi_a} vs {chi_b}")
    base = base_forcing_matrix(data)
    base_rank = int(base.rank())
    if base_rank != data.d - 1:
        raise AssertionError(
            f"{data.name}: half-turn base forcing fails; odd-evaluation rank={base_rank}, expected {data.d - 1}"
        )
    matching = matching_pair_forced_roots(data, c_poly, e_poly)

    expected_e = config.get("expected_E")
    if expected_e is not None:
        want = [q(v) for v in expected_e]
        got = [sp.Rational(e_poly.nth(i)) for i in range(e_poly.degree() + 1)]
        if got != want:
            raise AssertionError(f"{data.name}: E mismatch\n got={got}\nwant={want}")
    if "expected_mu" in config and tuple(config["expected_mu"]) != mu:
        raise AssertionError((data.name, mu, config["expected_mu"]))
    if "expected_chi" in config and int(config["expected_chi"]) != chi_a:
        raise AssertionError((data.name, chi_a, config["expected_chi"]))

    result: dict[str, Any] = {
        "name": data.name,
        "d": data.d,
        "n_lower_rectangle": n,
        "base_forcing_matrix_shape": [base.rows, base.cols],
        "base_forcing_rank": base_rank,
        "matrix_shape": [matrix.rows, matrix.cols],
        "matrix_rank_sympy": int(matrix.rank()),
        "matrix_rank_fraction": data.expected_measurements,
        "kernel_dimension": int(matrix.cols - matrix.rank()),
        "C_coefficients_ascending": poly_coeffs_ascending(c_poly, data.d - 2),
        "E_coefficients_ascending": poly_coeffs_ascending(e_poly, data.d - 3),
        "E_factor_QQ": str(sp.factor(e_poly.as_expr())),
        "gcd_C_E_QQ": str(sp.factor(sp.gcd(c_poly, e_poly).as_expr())),
        "E_squarefree": True,
        "n_real_roots_exact": n_real,
        "n_conjugate_pairs": n_pairs,
        "mu": list(mu),
        "chi_subset": chi_a,
        "chi_murnaghan_nakayama": chi_b,
        "matching_pair_checks": matching,
    }
    if e_poly.degree() == 4:
        disc = gr24_fibre_discriminant(e_poly)
        result["gr24_fibre_discriminant"] = qstr(disc)
        result["gr24_complex_regular_value"] = bool(disc != 0)
        result["gr24_real_fibre_count"] = 0 if disc < 0 else (2 if disc > 0 else "nonreduced")
        if "expected_gr24_discriminant" in config and disc != q(config["expected_gr24_discriminant"]):
            raise AssertionError((data.name, disc, config["expected_gr24_discriminant"]))
    return result


def global_character_crosscheck(max_n: int = 7) -> dict[str, int]:
    checked = 0
    for n in range(1, max_n + 1):
        for mu in partitions(2 * n):
            a = chi_two_row_subset(n, mu)
            b = chi_two_row_mn(n, mu)
            if a != b:
                raise AssertionError((n, mu, a, b))
            checked += 1
        if chi_two_row_subset(n, (1,) * (2 * n)) != catalan(n):
            raise AssertionError(f"Catalan identity failed at n={n}")
    return {"max_n": max_n, "partitions_checked": checked}


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--config", type=Path, help="optional JSON split datum")
    parser.add_argument("--out", type=Path, help="write JSON audit here")
    parser.add_argument("--character-max-n", type=int, default=7)
    args = parser.parse_args()

    verify_gr24_plucker_identity()
    verify_rational_half_turn_family()
    first_jet_report = verify_combined_first_jet_identity()
    char_report = global_character_crosscheck(args.character_max_n)
    canonical = canonical_realisation_check()

    configs: list[dict[str, Any]]
    if args.config:
        configs = [json.loads(args.config.read_text(encoding="utf-8"))]
    else:
        configs = list(DEFAULT_EXAMPLES)

    examples = [audit_one(c) for c in configs]

    # The original claimed d=11 defect-1 label versus the exact matching-pair consequence.
    d11_mu_all_real = (1,) * 8
    d11_chi_all_real = chi_two_row_subset(4, d11_mu_all_real)
    d11_claimed = chi_two_row_subset(4, (2, 1, 1, 1, 1, 1, 1))
    if d11_chi_all_real != 14 or d11_claimed != 4:
        raise AssertionError((d11_chi_all_real, d11_claimed))
    binary_character_tables = {
        str(n): [
            {
                "conjugate_pairs": q_pairs,
                "real_roots": 2 * n - 2 * q_pairs,
                "mu": [2] * q_pairs + [1] * (2 * n - 2 * q_pairs),
                "chi": chi_two_row_subset(
                    n, (2,) * q_pairs + (1,) * (2 * n - 2 * q_pairs)
                ),
            }
            for q_pairs in range(n + 1)
        ]
        for n in (4, 5)
    }
    if [row["chi"] for row in binary_character_tables["5"]] != [42, 14, 6, 2, 2, -10]:
        raise AssertionError("d13 lower binary-character table regression failed")

    budget = {str(r): root_budget_states(11, r) for r in range(0, 6)}
    if root_budget_states(7, 1) != [
        {"a": 0, "b": 0, "cost": 0, "child_d": 7, "weight_drop": 0},
        {"a": 0, "b": 1, "cost": 1, "child_d": 6, "weight_drop": 1},
    ]:
        raise AssertionError("defect-1 root-budget regression failed")

    script_path = Path(__file__).resolve()
    report: dict[str, Any] = {
        "status": "ALL_EXACT_CHECKS_PASSED",
        "python": sys.version.split()[0],
        "sympy": sp.__version__,
        "script_sha256": sha256_file(script_path),
        "character_crosscheck": char_report,
        "combined_first_jet_identity": first_jet_report,
        "rational_half_turn_family": "unit modulus and tangent slope identities passed",
        "canonical_inverse_dictionary": canonical,
        "examples": examples,
        "binary_character_tables_n4_n5": binary_character_tables,
        "d11_label_correction": {
            "natural_matching-pair_mu": list(d11_mu_all_real),
            "natural_matching-pair_chi": d11_chi_all_real,
            "previous_candidate_mu": [2, 1, 1, 1, 1, 1, 1],
            "previous_candidate_chi": d11_claimed,
            "note": "The candidate value 4 applies only if the interpolation target really has that root-orbit type; a same-side moved member of a symmetric pair still forces a real root.",
        },
        "root_budget_d11_defects_0_to_5": budget,
    }

    text = json.dumps(report, indent=2, ensure_ascii=False, sort_keys=True)
    print(text)
    print("CHARACTER_ZERO_LIFTING_ALL_EXACT_CHECKS_PASSED")
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(text + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
