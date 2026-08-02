#!/usr/bin/env python3
r"""Exact audit for the dyadic fold--lift--2-quotient theorem.

What this script checks, using exact arithmetic only
----------------------------------------------------
A. Algebra, by two independent implementations.
   A1. SymPy/QQ coefficient expansion of the resonant first jet

       d/dc \hat W_c(H(t)P(t^2), H(t)Q(t^2))|_{c=0}
       = 2 t^2 H(i t)H(-i t) Wr(P,Q)(-t^2).

   A2. A separate pure-Python Fraction/Gaussian-rational polynomial engine
       checks the same identity without SymPy.  It also checks the exact bridge

       t^(-1) J_0(F_+(P,Q)) = -Wr_t(F_-(P,Q)).

   A3. The secant pullback identity

       Delta_z(H A(t^2), H B(t^2))
       = H(z)H(conj z) Delta_{z^2}(A,B)

       is checked over exact Gaussian rationals.

   A4. The imaginary-axis block is independently audited by the exact
       Vandermonde determinant

       det[r_j^(2k+1)] = (product_j r_j)
                         (product_{i<j}(r_j^2-r_i^2)),

       and the common-factor absorption degree budget is exhaustively checked.

B. Geometry/combinatorics.
   B0. Every monomial Pluecker coordinate is classified by parity, and its
       2-core is checked: mixed -> empty, even-even -> (1), odd-odd -> (2,1).

   B1. The 2-abacus calculation for the pure-even fixed component:

       core = (1),  quotient = ((r-1,r-1), empty),
       maximal ambient partition = (2r-1,2r-2).

   B2. Standard domino tableaux of

       (2r-1,2r-2)/(1)

       are counted in two independent ways:
       direct recursive rim-domino removal, and the hook-length formula for
       SYT(r-1,r-1).  Both equal Catalan C_{r-1}.

   B3. Direct enumeration of two-row rectangular SYT checks the Purbhoo-side
       tableau group identities and counts:

       pr^(2m)=1, ev^2=1, ev pr ev=pr^(-1),
       #Fix(pr^m on SYT(m,m)) = #domino tableaux of (m,m)
                                = binom(m, floor(m/2)).

The script does NOT machine-prove the external theorems of
Mukhin--Tarasov--Varchenko or Purbhoo.  It verifies every algebraic and
finite combinatorial identity used to specialize those theorems here, and it
records their exact citation scope.  The Purbhoo real-root tableau label is
used only chamberwise after a root order and circular cut are fixed; no global
single-valued label across the discriminant is asserted.  In particular, the
script does not invoke any unproved extension to arbitrary cycle type.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
import random
from functools import lru_cache
from fractions import Fraction
from pathlib import Path
from typing import Iterable, Iterator, Sequence

import sympy as sp


# ---------------------------------------------------------------------------
# Basic exact polynomial arithmetic over QQ, independent of SymPy
# ---------------------------------------------------------------------------
Q = Fraction
Gaussian = tuple[Q, Q]  # (real, imaginary)


def q(x: int | Q) -> Q:
    return x if isinstance(x, Q) else Q(x)


def trim(a: Sequence[Q]) -> list[Q]:
    out = [q(x) for x in a]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out or [Q(0)]


def padd(a: Sequence[Q], b: Sequence[Q]) -> list[Q]:
    n = max(len(a), len(b))
    out = [Q(0)] * n
    for i in range(n):
        out[i] = (a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
    return trim(out)


def psub(a: Sequence[Q], b: Sequence[Q]) -> list[Q]:
    n = max(len(a), len(b))
    out = [Q(0)] * n
    for i in range(n):
        out[i] = (a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)
    return trim(out)


def pscale(a: Sequence[Q], s: Q | int) -> list[Q]:
    return trim([q(s) * x for x in a])


def pmul(a: Sequence[Q], b: Sequence[Q]) -> list[Q]:
    out = [Q(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            out[i + j] += ai * bj
    return trim(out)


def pderiv(a: Sequence[Q]) -> list[Q]:
    if len(a) <= 1:
        return [Q(0)]
    return trim([Q(i) * a[i] for i in range(1, len(a))])


def compose_square(a: Sequence[Q]) -> list[Q]:
    out = [Q(0)] * (2 * (len(a) - 1) + 1)
    for k, ak in enumerate(a):
        out[2 * k] = ak
    return trim(out)


def compose_neg_square(a: Sequence[Q]) -> list[Q]:
    out = [Q(0)] * (2 * (len(a) - 1) + 1)
    for k, ak in enumerate(a):
        out[2 * k] = ak if k % 2 == 0 else -ak
    return trim(out)


def shift_poly(a: Sequence[Q], k: int) -> list[Q]:
    return trim([Q(0)] * k + list(a))


def gadd(z: Gaussian, w: Gaussian) -> Gaussian:
    return z[0] + w[0], z[1] + w[1]


def gsub(z: Gaussian, w: Gaussian) -> Gaussian:
    return z[0] - w[0], z[1] - w[1]


def gmul(z: Gaussian, w: Gaussian) -> Gaussian:
    return z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0]


def gconj(z: Gaussian) -> Gaussian:
    return z[0], -z[1]


def gpow(z: Gaussian, n: int) -> Gaussian:
    out: Gaussian = (Q(1), Q(0))
    base = z
    k = n
    while k:
        if k & 1:
            out = gmul(out, base)
        base = gmul(base, base)
        k >>= 1
    return out


def geval_real_poly(a: Sequence[Q], z: Gaussian) -> Gaussian:
    out: Gaussian = (Q(0), Q(0))
    for ak in reversed(a):
        out = gadd(gmul(out, z), (ak, Q(0)))
    return out


def gpoly_mul(a: Sequence[Gaussian], b: Sequence[Gaussian]) -> list[Gaussian]:
    out: list[Gaussian] = [(Q(0), Q(0)) for _ in range(len(a) + len(b) - 1)]
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            out[i + j] = gadd(out[i + j], gmul(ai, bj))
    while len(out) > 1 and out[-1] == (0, 0):
        out.pop()
    return out


def i_power(k: int) -> Gaussian:
    return ((Q(1), Q(0)), (Q(0), Q(1)), (Q(-1), Q(0)), (Q(0), Q(-1)))[k % 4]


def chebyshev_u_derivative_at_zero(n: int) -> int:
    """Exact U_n'(0).  U_{2a}'(0)=0 and U_{2a+1}'(0)=2(-1)^a(a+1)."""
    if n % 2 == 0:
        return 0
    a = (n - 1) // 2
    return 2 * ((-1) ** a) * (a + 1)


def chebyshev_u_at_zero(n: int) -> int:
    """Exact U_n(0): zero for odd n, (-1)^(n/2) for even n."""
    return 0 if n % 2 else (-1) ** (n // 2)


def qwronski_at_zero_fraction(U: Sequence[Q], V: Sequence[Q]) -> list[Q]:
    r"""Coefficient definition of \hat W_0, no SymPy."""
    D = max(len(U), len(V)) - 1
    u = list(U) + [Q(0)] * (D + 1 - len(U))
    v = list(V) + [Q(0)] * (D + 1 - len(V))
    out = [Q(0)] * (2 * D + 1)
    for p in range(D + 1):
        for r in range(p + 1, D + 1):
            plucker = u[p] * v[r] - u[r] * v[p]
            out[p + r] += Q(chebyshev_u_at_zero(r - p - 1)) * plucker
    return trim(out)


def classical_wronski_fraction(P: Sequence[Q], R: Sequence[Q]) -> list[Q]:
    return psub(pmul(P, pderiv(R)), pmul(pderiv(P), R))


def compose_minus_square(a: Sequence[Q]) -> list[Q]:
    """a(-t^2)."""
    return compose_neg_square(a)


def qwronski_first_jet_fraction(U: Sequence[Q], V: Sequence[Q]) -> list[Q]:
    r"""Coefficient definition of d/dc \hat W_c|_0, no SymPy."""
    D = max(len(U), len(V)) - 1
    u = list(U) + [Q(0)] * (D + 1 - len(U))
    v = list(V) + [Q(0)] * (D + 1 - len(V))
    out = [Q(0)] * (2 * D + 1)
    for p in range(D + 1):
        for r in range(p + 1, D + 1):
            plucker = u[p] * v[r] - u[r] * v[p]
            deriv = chebyshev_u_derivative_at_zero(r - p - 1)
            out[p + r] += Q(deriv) * plucker
    return trim(out)


def closed_first_jet_fraction(H: Sequence[Q], P: Sequence[Q], R: Sequence[Q]) -> list[Q]:
    """Closed form 2t^2 H(it)H(-it) Wr(P,R)(-t^2), no SymPy."""
    hit = [gmul((hk, Q(0)), i_power(k)) for k, hk in enumerate(H)]
    hmit = [gmul((hk, Q(0)), i_power(-k)) for k, hk in enumerate(H)]
    norm_g = gpoly_mul(hit, hmit)
    assert all(im == 0 for _, im in norm_g), norm_g
    norm = trim([re for re, _ in norm_g])

    wr = psub(pmul(P, pderiv(R)), pmul(pderiv(P), R))
    wr_neg_sq = compose_neg_square(wr)
    return pmul(norm, pscale(shift_poly(wr_neg_sq, 2), 2))


def random_qpoly(rng: random.Random, degree: int, bound: int = 5) -> list[Q]:
    co = [Q(rng.randint(-bound, bound)) for _ in range(degree + 1)]
    if co[-1] == 0:
        co[-1] = Q(rng.choice([-3, -2, -1, 1, 2, 3]))
    return trim(co)


def fraction_determinant(matrix: Sequence[Sequence[Q | int]]) -> Q:
    """Determinant by exact Fraction Gaussian elimination, independent of SymPy."""
    a = [[q(v) for v in row] for row in matrix]
    n = len(a)
    if any(len(row) != n for row in a):
        raise ValueError("determinant requires a square matrix")
    det = Q(1)
    for col in range(n):
        pivot = next((r for r in range(col, n) if a[r][col] != 0), None)
        if pivot is None:
            return Q(0)
        if pivot != col:
            a[col], a[pivot] = a[pivot], a[col]
            det = -det
        pv = a[col][col]
        det *= pv
        for j in range(col, n):
            a[col][j] /= pv
        for r in range(col + 1, n):
            factor = a[r][col]
            if factor == 0:
                continue
            for j in range(col, n):
                a[r][j] -= factor * a[col][j]
    return det


def run_imaginary_block_checks(max_n: int) -> list[dict]:
    """Exact interpolation audit for D(s)=s L(s^2), deg L <= 2n-1."""
    rows: list[dict] = []
    for n in range(2, max_n + 1):
        m = 2 * n
        radii = list(range(1, m + 1))
        matrix = [[Q(r) ** (2 * k + 1) for k in range(m)] for r in radii]
        det = fraction_determinant(matrix)
        expected = Q(math.prod(radii))
        for i in range(m):
            for j in range(i + 1, m):
                expected *= Q(radii[j] ** 2 - radii[i] ** 2)
        assert det == expected != 0
        rows.append(
            {
                "n": n,
                "imaginary_constraints": m,
                "odd_polynomial_max_degree": 4 * n - 1,
                "L_max_degree": 2 * n - 1,
                "exact_Vandermonde_rank": m,
                "determinant_sign": 1 if det > 0 else -1,
                "determinant_bit_length": abs(det.numerator).bit_length(),
            }
        )
    return rows


def run_degree_budget_checks(max_n: int) -> list[dict]:
    """Exhaust the integer inequalities used in the strong separator lift."""
    rows: list[dict] = []
    for n in range(2, max_n + 1):
        checked = 0
        # Top stratum: h + 2n <= 2n forces h=e=0.
        for h in range(0, 2 * n + 1):
            if h + 2 * n <= 2 * n:
                assert h == 0
                assert h // 2 == 0
                checked += 1
        # Lower strata: h+2k<=2n and 2e<=h imply enough equations survive.
        for k in range(1, n):
            for h in range(0, 2 * n - 2 * k + 1):
                for e in range(0, h // 2 + 1):
                    assert h + 2 * k <= 2 * n
                    assert 2 * e <= h
                    assert e <= n - k
                    surviving = (2 * n - 2) - e
                    assert surviving >= n + k - 2
                    assert surviving >= 2 * k - 1
                    checked += 1
        rows.append({"n": n, "integer_degree_budget_cases_checked": checked})
    return rows


# ---------------------------------------------------------------------------
# SymPy route for the resonant first jet
# ---------------------------------------------------------------------------
t, x, c = sp.symbols("t x c")


def sympy_coeff(poly: sp.Expr, k: int) -> sp.Expr:
    return sp.Poly(sp.expand(poly), t).nth(k)


def qwronski_first_jet_sympy(U: sp.Expr, V: sp.Expr, D: int) -> sp.Expr:
    u = [sympy_coeff(U, j) for j in range(D + 1)]
    v = [sympy_coeff(V, j) for j in range(D + 1)]
    out = sp.Integer(0)
    for p in range(1, D + 2):
        for r in range(p + 1, D + 2):
            plucker = u[p - 1] * v[r - 1] - u[r - 1] * v[p - 1]
            deriv = sp.diff(sp.chebyshevu(r - p - 1, c), c).subs(c, 0)
            out += deriv * plucker * t ** (p + r - 2)
    return sp.expand(out)


def closed_first_jet_sympy(H: sp.Expr, P: sp.Expr, R: sp.Expr) -> sp.Expr:
    wr = sp.expand(P * sp.diff(R, x) - sp.diff(P, x) * R)
    return sp.expand(
        2
        * t**2
        * H.subs(t, sp.I * t)
        * H.subs(t, -sp.I * t)
        * wr.subs(x, -t**2)
    )


def list_to_sympy(a: Sequence[Q], var: sp.Symbol) -> sp.Expr:
    return sp.expand(sum(sp.Rational(z.numerator, z.denominator) * var**k for k, z in enumerate(a)))


# ---------------------------------------------------------------------------
# Partitions, 2-abacus, tableaux, domino chains
# ---------------------------------------------------------------------------
Partition = tuple[int, ...]
Tableau2 = tuple[tuple[int, ...], tuple[int, ...]]


def normalize_partition(part: Sequence[int]) -> Partition:
    p = list(part)
    while p and p[-1] == 0:
        p.pop()
    if any(p[i] < p[i + 1] for i in range(len(p) - 1)):
        raise ValueError(f"not a partition: {part}")
    return tuple(p)


def partition_size(part: Sequence[int]) -> int:
    return sum(part)


def beads_from_partition(part: Sequence[int], d: int = 2) -> tuple[int, ...]:
    """Purbhoo/Grassmannian beta-set J(lambda), with exactly d beads."""
    p = list(part) + [0] * (d - len(part))
    if len(p) > d:
        raise ValueError("partition has too many rows")
    # J = {lambda_{d+1-i} + i - 1 : i=1,...,d}
    return tuple(sorted(p[d - i] + i - 1 for i in range(1, d + 1)))


def partition_from_beads(beads: Sequence[int], d: int = 2) -> Partition:
    b = sorted(beads)
    if len(b) != d:
        raise ValueError("wrong bead count")
    p = [0] * d
    for i in range(1, d + 1):
        p[d - i] = b[i - 1] - (i - 1)
    return normalize_partition(p)


def two_core_and_quotient(part: Sequence[int], d: int = 2) -> tuple[Partition, tuple[Partition, Partition], tuple[int, int]]:
    beads = beads_from_partition(part, d)
    runners: list[list[int]] = [[], []]
    for b in beads:
        runners[b % 2].append((b - (b % 2)) // 2)
    quotients: list[Partition] = []
    core_beads: list[int] = []
    for k in (0, 1):
        qs = sorted(runners[k])
        s = len(qs)
        lam = [0] * s
        for i in range(1, s + 1):
            lam[s - i] = qs[i - 1] - (i - 1)
        quotients.append(normalize_partition(lam))
        core_beads.extend(k + 2 * j for j in range(s))
    core = partition_from_beads(sorted(core_beads), d)
    return core, (quotients[0], quotients[1]), (len(runners[0]), len(runners[1]))


def plucker_partition(p: int, q_index: int) -> Partition:
    """Partition indexing the 2x2 minor in monomial columns p<q (0-based)."""
    if not (0 <= p < q_index):
        raise ValueError((p, q_index))
    return normalize_partition((q_index - 1, p))


def run_fixed_component_core_checks(max_n: int) -> list[dict]:
    rows: list[dict] = []
    for n in range(2, max_n + 1):
        counts = {"mixed_core_empty": 0, "even_even_core_1": 0, "odd_odd_core_21": 0}
        for p in range(0, 2 * n + 1):
            for q_index in range(p + 1, 2 * n + 1):
                lam = plucker_partition(p, q_index)
                core, _, spectrum = two_core_and_quotient(lam, d=2)
                if p % 2 == 0 and q_index % 2 == 0:
                    assert core == (1,) and spectrum in ((2, 0), (0, 2))
                    counts["even_even_core_1"] += 1
                elif p % 2 == 1 and q_index % 2 == 1:
                    assert core == (2, 1) and spectrum in ((2, 0), (0, 2))
                    counts["odd_odd_core_21"] += 1
                else:
                    assert core == () and spectrum == (1, 1)
                    counts["mixed_core_empty"] += 1

        # Dimensions of the three fixed components of Gr(2,V_+ direct-sum V_-).
        component_dimensions = {
            "pure_even_Gr(2,n+1)": 2 * (n - 1),
            "mixed_Pn_x_Pn-1": 2 * n - 1,
            "pure_odd_Gr(2,n)": 2 * (n - 2),
        }
        rows.append({"n": n, "coordinate_counts": counts, "component_dimensions": component_dimensions})
    return rows


def hook_length_count(part: Sequence[int]) -> int:
    p = normalize_partition(part)
    n = sum(p)
    den = 1
    for i, row_len in enumerate(p):
        for j in range(row_len):
            below = sum(1 for ii in range(i + 1, len(p)) if p[ii] > j)
            right = row_len - j - 1
            den *= right + below + 1
    return math.factorial(n) // den


def catalan(n: int) -> int:
    return math.comb(2 * n, n) // (n + 1)


def partition_contains(outer: Sequence[int], inner: Sequence[int]) -> bool:
    n = max(len(outer), len(inner))
    a = list(outer) + [0] * (n - len(outer))
    b = list(inner) + [0] * (n - len(inner))
    return all(a[i] >= b[i] for i in range(n))


def partition_cells(part: Sequence[int]) -> frozenset[tuple[int, int]]:
    return frozenset((i, j) for i, row in enumerate(part) for j in range(row))


def removable_domino_predecessors(part: Partition, inner: Partition) -> tuple[Partition, ...]:
    """All mu with inner subset mu subset part and part/mu one rim domino."""
    L = len(part)
    out: set[Partition] = set()
    for candidate in itertools.product(*(range(row + 1) for row in part)):
        # Reject non-Young shapes before normalization; e.g. (0,1).
        if any(candidate[i] < candidate[i + 1] for i in range(L - 1)):
            continue
        mu = normalize_partition(candidate)
        padded = list(mu) + [0] * (L - len(mu))
        if sum(part) - sum(padded) != 2:
            continue
        if any(padded[i] < padded[i + 1] for i in range(L - 1)):
            continue
        if not partition_contains(mu, inner):
            continue
        removed = partition_cells(part) - partition_cells(mu)
        if len(removed) != 2:
            continue
        a, b = tuple(removed)
        if abs(a[0] - b[0]) + abs(a[1] - b[1]) != 1:
            continue
        out.add(mu)
    return tuple(sorted(out, reverse=True))


@lru_cache(maxsize=None)
def count_standard_domino_tableaux(outer: Partition, inner: Partition = ()) -> int:
    outer = normalize_partition(outer)
    inner = normalize_partition(inner)
    if outer == inner:
        return 1
    if not partition_contains(outer, inner):
        return 0
    if (partition_size(outer) - partition_size(inner)) % 2:
        return 0
    return sum(
        count_standard_domino_tableaux(mu, inner)
        for mu in removable_domino_predecessors(outer, inner)
    )


def syts_two_by_m(m: int) -> Iterator[Tableau2]:
    """All SYT of shape (m,m), via ballot subsets for the top row."""
    N = 2 * m
    for top_tuple in itertools.combinations(range(1, N + 1), m):
        top_set = set(top_tuple)
        top_seen = bottom_seen = 0
        valid = True
        for k in range(1, N + 1):
            if k in top_set:
                top_seen += 1
            else:
                bottom_seen += 1
            if bottom_seen > top_seen:
                valid = False
                break
        if valid:
            bottom = tuple(k for k in range(1, N + 1) if k not in top_set)
            yield tuple(top_tuple), bottom


def promote(T: Tableau2) -> Tableau2:
    rows = [list(T[0]), list(T[1])]
    m = len(rows[0])
    pos: dict[int, tuple[int, int]] = {}
    for i in range(2):
        for j in range(m):
            pos[rows[i][j]] = i, j
    i, j = pos[1]
    rows[i][j] = None  # type: ignore[assignment]
    while True:
        candidates: list[tuple[int, int, int]] = []
        if j + 1 < m and rows[i][j + 1] is not None:
            candidates.append((rows[i][j + 1], i, j + 1))  # type: ignore[arg-type]
        if i + 1 < 2 and rows[i + 1][j] is not None:
            candidates.append((rows[i + 1][j], i + 1, j))  # type: ignore[arg-type]
        if not candidates:
            break
        value, ni, nj = min(candidates)
        rows[i][j] = value
        rows[ni][nj] = None  # type: ignore[assignment]
        i, j = ni, nj
    for ii in range(2):
        for jj in range(m):
            if rows[ii][jj] is not None:
                rows[ii][jj] -= 1  # type: ignore[operator]
    rows[i][j] = 2 * m
    return tuple(tuple(int(v) for v in row) for row in rows)  # type: ignore[misc]


def tableau_power(T: Tableau2, k: int) -> Tableau2:
    out = T
    for _ in range(k):
        out = promote(out)
    return out


def evacuate_rectangle(T: Tableau2) -> Tableau2:
    N = 2 * len(T[0])
    m = len(T[0])
    return tuple(
        tuple(N + 1 - T[1 - i][m - 1 - j] for j in range(m))
        for i in range(2)
    )  # type: ignore[return-value]


# ---------------------------------------------------------------------------
# Audit routines
# ---------------------------------------------------------------------------

def run_algebra_checks(rng: random.Random, trials: int) -> dict:
    sympy_cases = []
    fraction_cases = []
    secant_cases = []

    for trial in range(trials):
        hdeg = rng.randint(0, 5)
        pdeg = rng.randint(1, 5)
        rdeg = rng.randint(0, 5)
        Hq = random_qpoly(rng, hdeg)
        Pq = random_qpoly(rng, pdeg)
        Rq = random_qpoly(rng, rdeg)
        wrq = psub(pmul(Pq, pderiv(Rq)), pmul(pderiv(Pq), Rq))
        if wrq == [0]:
            Rq = padd(Rq, [1, 1])

        Uq = pmul(Hq, compose_square(Pq))
        Vq = pmul(Hq, compose_square(Rq))

        # The half-turn base-locus equation vanishes identically on the
        # common-factor envelope H(t) * F_+(P,Q).
        assert qwronski_at_zero_fraction(Uq, Vq) == [Q(0)]

        lhs_fraction = qwronski_first_jet_fraction(Uq, Vq)
        rhs_fraction = closed_first_jet_fraction(Hq, Pq, Rq)
        assert lhs_fraction == rhs_fraction, (trial, lhs_fraction, rhs_fraction)

        # Primitive bridge: for H=1, J_0(F_+)/t is minus the ordinary
        # Wronskian of F_-(P,Q) = (P(-t^2),Q(-t^2)).
        primitive_jet = closed_first_jet_fraction([Q(1)], Pq, Rq)
        assert primitive_jet[0] == 0
        jet_div_t = trim(primitive_jet[1:])
        FmP = compose_minus_square(Pq)
        FmR = compose_minus_square(Rq)
        upper_classical = classical_wronski_fraction(FmP, FmR)
        assert jet_div_t == pscale(upper_classical, -1)

        fraction_cases.append(
            {
                "trial": trial,
                "deg_H": len(Hq) - 1,
                "deg_P": len(Pq) - 1,
                "deg_Q": len(Rq) - 1,
                "upper_degree": max(len(Uq), len(Vq)) - 1,
            }
        )

        Hs = list_to_sympy(Hq, t)
        Ps = list_to_sympy(Pq, x)
        Rs = list_to_sympy(Rq, x)
        Us = sp.expand(Hs * Ps.subs(x, t**2))
        Vs = sp.expand(Hs * Rs.subs(x, t**2))
        D = max(int(sp.degree(Us, t)), int(sp.degree(Vs, t)))
        lhs_sympy = qwronski_first_jet_sympy(Us, Vs, D)
        rhs_sympy = closed_first_jet_sympy(Hs, Ps, Rs)
        assert sp.expand(lhs_sympy - rhs_sympy) == 0
        # Cross-check the two engines coefficient-by-coefficient.
        lhs_sympy_list = trim(
            [
                Q(int(sp.Rational(sp.Poly(lhs_sympy, t).nth(k)).p), int(sp.Rational(sp.Poly(lhs_sympy, t).nth(k)).q))
                for k in range(max(1, int(sp.degree(lhs_sympy, t)) + 1 if lhs_sympy != 0 else 1))
            ]
        )
        assert lhs_sympy_list == lhs_fraction
        sympy_cases.append({"trial": trial, "D": D})

        # Exact Gaussian-rational secant pullback check.
        while True:
            z: Gaussian = (Q(rng.randint(-5, 5), rng.randint(1, 5)), Q(rng.randint(1, 5), rng.randint(1, 5)))
            if z[1] != 0:
                break
        zbar = gconj(z)
        z2 = gmul(z, z)
        zbar2 = gmul(zbar, zbar)
        Hz, Hzb = geval_real_poly(Hq, z), geval_real_poly(Hq, zbar)
        Az2, Azb2 = geval_real_poly(Pq, z2), geval_real_poly(Pq, zbar2)
        Bz2, Bzb2 = geval_real_poly(Rq, z2), geval_real_poly(Rq, zbar2)
        upper = gsub(gmul(gmul(Hz, Az2), gmul(Hzb, Bzb2)), gmul(gmul(Hzb, Azb2), gmul(Hz, Bz2)))
        lower = gsub(gmul(Az2, Bzb2), gmul(Azb2, Bz2))
        expected = gmul(gmul(Hz, Hzb), lower)
        assert upper == expected
        assert Hz == gconj(Hzb), (Hz, Hzb)
        secant_cases.append(
            {
                "trial": trial,
                "z": [str(z[0]), str(z[1])],
                "z_squared": [str(z2[0]), str(z2[1])],
            }
        )

    # One generic symbolic secant identity with independent z,w.
    z, w = sp.symbols("z w")
    a0, a1, a2, b0, b1, b2, h0, h1, h2 = sp.symbols("a0 a1 a2 b0 b1 b2 h0 h1 h2")
    A = a0 + a1 * x + a2 * x**2
    B = b0 + b1 * x + b2 * x**2
    H = h0 + h1 * t + h2 * t**2
    expr = (
        H.subs(t, z) * A.subs(x, z**2) * H.subs(t, w) * B.subs(x, w**2)
        - H.subs(t, w) * A.subs(x, w**2) * H.subs(t, z) * B.subs(x, z**2)
        - H.subs(t, z)
        * H.subs(t, w)
        * (A.subs(x, z**2) * B.subs(x, w**2) - A.subs(x, w**2) * B.subs(x, z**2))
    )
    assert sp.expand(expr) == 0

    return {
        "status": "PASS",
        "sympy_QQ_first_jet_trials": sympy_cases,
        "independent_Fraction_first_jet_trials": fraction_cases,
        "exact_Gaussian_secant_trials": secant_cases,
        "generic_symbolic_secant_identity": "PASS",
    }


def run_quotient_and_domino_checks(max_r: int) -> list[dict]:
    rows = []
    for r in range(2, max_r + 1):
        core = (1,)
        lam = (2 * r - 1, 2 * r - 2)
        got_core, quotient, spectrum = two_core_and_quotient(lam, d=2)
        assert got_core == core
        assert quotient in (((r - 1, r - 1), ()), ((), (r - 1, r - 1)))
        assert spectrum in ((2, 0), (0, 2))

        direct_domino = count_standard_domino_tableaux(lam, core)
        quotient_hook = hook_length_count((r - 1, r - 1))
        cat = catalan(r - 1)
        assert direct_domino == quotient_hook == cat

        # Check every even-even Pluecker index and its explicit quotient formula.
        coordinate_checks = 0
        for a in range(0, r):
            for b in range(a + 1, r + 1):
                ambient_partition = (2 * b - 1, 2 * a)
                c0, quot, spec = two_core_and_quotient(ambient_partition, d=2)
                assert c0 == core
                expected = normalize_partition((b - 1, a))
                assert quot in ((expected, ()), ((), expected))
                assert spec in ((2, 0), (0, 2))
                coordinate_checks += 1

        # Full ambient rectangle: this is the overclaim guard.
        m = 2 * r - 1
        full_rect = (m, m)
        full_core, full_quotient, full_spectrum = two_core_and_quotient(full_rect, d=2)
        assert full_core == ()
        expected_rows = sorted([r, r - 1], reverse=True)
        got_rows = sorted([p[0] if p else 0 for p in full_quotient], reverse=True)
        assert got_rows == expected_rows
        assert full_spectrum == (1, 1)
        full_domino_direct = count_standard_domino_tableaux(full_rect, ())
        full_domino_formula = math.comb(2 * r - 1, r - 1)
        assert full_domino_direct == full_domino_formula
        assert full_domino_direct != cat

        rows.append(
            {
                "r": r,
                "signal_dimensions": {"folded": r + 1, "upper": 2 * r + 1},
                "core": list(got_core),
                "max_partition": list(lam),
                "two_quotient": [list(quotient[0]), list(quotient[1])],
                "fixed_component_spectrum": list(spectrum),
                "even_even_Pluecker_coordinates_checked": coordinate_checks,
                "direct_domino_count_core1_skew": direct_domino,
                "hook_length_lower_rectangle": quotient_hook,
                "Catalan": cat,
                "full_rectangle_domino_count": full_domino_direct,
                "full_rectangle_formula": full_domino_formula,
            }
        )
    return rows


def run_promotion_checks(max_m: int, relation_max_m: int) -> list[dict]:
    rows = []
    for m in range(1, max_m + 1):
        tableaux = list(syts_two_by_m(m))
        total = len(tableaux)
        assert total == catalan(m) == hook_length_count((m, m))

        half_fixed = 0
        relation_checks = 0
        for T in tableaux:
            half_fixed += int(tableau_power(T, m) == T)
            if m <= relation_max_m:
                ev = evacuate_rectangle(T)
                assert evacuate_rectangle(ev) == T
                assert tableau_power(T, 2 * m) == T
                lhs = evacuate_rectangle(promote(ev))
                rhs = tableau_power(T, 2 * m - 1)
                assert lhs == rhs
                relation_checks += 1

        domino_direct = count_standard_domino_tableaux((m, m), ())
        domino_formula = math.comb(m, m // 2)
        assert half_fixed == domino_direct == domino_formula
        rows.append(
            {
                "m": m,
                "shape": [m, m],
                "N_boxes": 2 * m,
                "SYT_count": total,
                "Fix_promotion_half_power": half_fixed,
                "direct_domino_count": domino_direct,
                "binomial_formula": domino_formula,
                "dihedral_relations_checked_on_tableaux": relation_checks,
            }
        )
    return rows


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--seed", type=int, default=20260802)
    parser.add_argument("--trials", type=int, default=32)
    parser.add_argument("--max-r", type=int, default=9)
    parser.add_argument("--max-promotion-m", type=int, default=9)
    parser.add_argument("--relation-max-m", type=int, default=7)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()

    rng = random.Random(args.seed)
    algebra = run_algebra_checks(rng, args.trials)
    imaginary_block = run_imaginary_block_checks(args.max_r)
    degree_budget = run_degree_budget_checks(args.max_r)
    fixed_components = run_fixed_component_core_checks(args.max_r)
    quotient = run_quotient_and_domino_checks(args.max_r)
    promotion = run_promotion_checks(args.max_promotion_m, args.relation_max_m)

    script_path = Path(__file__).resolve()
    report = {
        "status": "ALL_EXACT_CHECKS_PASSED",
        "script": script_path.name,
        "script_sha256": hashlib.sha256(script_path.read_bytes()).hexdigest(),
        "seed": args.seed,
        "algebra": algebra,
        "imaginary_axis_Vandermonde_descent": imaginary_block,
        "strong_lift_degree_budget": degree_budget,
        "half_turn_fixed_component_2cores": fixed_components,
        "core1_2quotient_and_Catalan": quotient,
        "promotion_evacuation_and_full_fixed_locus": promotion,
        "scope_guard": {
            "Purbhoo_theorem_machine_proved_here": False,
            "MTV_reality_theorem_machine_proved_here": False,
            "external_results_used_in_markdown": [
                "Purbhoo, Trans. AMS 365 (2013), Theorems 1.7-1.8, Lemmas 2.6-2.7, Lemma 4.5, Theorem 4.8, and Lemma 4.12",
                "Purbhoo, Adv. Math. 224 (2010), chamberwise tableau coordinates and real-root Wronski monodromy",
                "Mukhin-Tarasov-Varchenko reality theorem as quoted in Purbhoo Theorem 1.2",
            ],
            "tableau_label_scope": "Chamberwise after fixing the ordered real roots and a circular cut; no global single-valued label across the discriminant is claimed.",
            "Purbhoo_ribbon_fibre_scope": "Theorem 1.7 directly supplies the ribbon-tableau fixed-fibre description for generic C2-fixed targets; arbitrary squarefree positive-root targets are handled by the explicit fold square plus MTV and chamberwise transport.",
            "arbitrary_cycle_type_character_extension_used": False,
            "Levinson_Purbhoo_scope": "Only partitions with parts 1 and 2 are a proved topological-degree theorem; no broader claim is used.",
        },
    }

    text = json.dumps(report, indent=2, ensure_ascii=False) + "\n"
    if args.out:
        args.out.write_text(text, encoding="utf-8")
    print(text, end="")
    print("DYADIC_FOLD_LIFT_TABLEAUX_ALL_CHECKS_PASSED")


if __name__ == "__main__":
    main()
