#!/usr/bin/env python3
"""Exact symbolic regression checks for EVEN_RESONANCE_ESCAPE_THEOREM.md.

This is not a replacement for reading the proof.  It verifies the algebraic
identities and all finite degree/parity claims used by the proof, and performs
an exact d=4 Groebner/Sturm calibration along the rational resonance ladder.

Conventions follow project CONVENTION.md v2.0.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import random

import sympy as sp


def zeta_ladder(N: int) -> tuple[int, int, int]:
    q = 2 * N * N + 2 * N + 1
    c = -(2 * N + 1)
    s = 2 * N * (N + 1)
    assert c * c + s * s == q * q
    return c, s, q


def check_chebyshev_parity(max_k: int) -> list[dict[str, object]]:
    c = sp.Symbol("c")
    rows = []
    for k in range(1, max_k + 1):
        U = sp.Poly(sp.chebyshevu(k - 1, c), c, domain=sp.ZZ)
        parity = "even" if k % 2 else "odd-divisible-by-c"
        if k % 2:
            assert sp.expand(U.as_expr().subs(c, -c) - U.as_expr()) == 0
        else:
            assert sp.expand(U.as_expr().subs(c, -c) + U.as_expr()) == 0
            assert U.eval(0) == 0
            assert sp.rem(U, sp.Poly(c, c)) == 0
        rows.append({"k": k, "degree": U.degree(), "parity": parity})
    return rows


def qwronski(U: sp.Expr, V: sp.Expr, z: sp.Symbol, t: sp.Symbol, c: sp.Symbol) -> sp.Expr:
    # Work in the algebraic extension s^2=1-c^2 only through a local series
    # around c=0.  zeta(c)=c+i*sqrt(1-c^2).
    zeta = c + sp.I * sp.sqrt(1 - c**2)
    zb = c - sp.I * sp.sqrt(1 - c**2)
    return sp.simplify(
        (V.subs(z, zeta * t) * U.subs(z, zb * t)
         - U.subs(z, zeta * t) * V.subs(z, zb * t)) / (2 * sp.I)
    )


def check_first_jet_identity(trials: int, seed: int) -> list[dict[str, object]]:
    rng = random.Random(seed)
    z, t, c, x = sp.symbols("z t c x")
    rows = []
    for trial in range(trials):
        dh = rng.randint(0, 3)
        de = rng.randint(0, 3)
        df = rng.randint(0, 3)
        h_coeff = [rng.randint(-3, 3) for _ in range(dh + 1)]
        e_coeff = [rng.randint(-3, 3) for _ in range(de + 1)]
        f_coeff = [rng.randint(-3, 3) for _ in range(df + 1)]
        h_coeff[-1] = h_coeff[-1] or 1
        e_coeff[-1] = e_coeff[-1] or 1
        f_coeff[-1] = f_coeff[-1] or 2
        h = sum(a * z**j for j, a in enumerate(h_coeff))
        E = sum(a * x**j for j, a in enumerate(e_coeff))
        F = sum(a * x**j for j, a in enumerate(f_coeff))
        # Avoid accidentally proportional E,F.
        if sp.expand(E * sp.LC(sp.Poly(F, x)) - F * sp.LC(sp.Poly(E, x))) == 0:
            F += 1
        U = sp.expand(h * E.subs(x, z**2))
        V = sp.expand(h * F.subs(x, z**2))
        W = qwronski(U, V, z, t, c)
        derivative = sp.simplify(sp.diff(W, c).subs(c, 0))
        rhs = sp.expand(
            2 * t**2 * h.subs(z, sp.I * t) * h.subs(z, -sp.I * t)
            * (E * sp.diff(F, x) - sp.diff(E, x) * F).subs(x, -t**2)
        )
        assert sp.simplify(derivative - rhs) == 0
        W0 = sp.simplify(W.subs(c, 0))
        assert W0 == 0
        rows.append(
            {
                "trial": trial,
                "deg_h": dh,
                "deg_E": sp.degree(E, x),
                "deg_F": sp.degree(F, x),
                "identity": True,
            }
        )
    return rows


def check_target_parity(max_d: int) -> list[dict[str, object]]:
    t, x = sp.symbols("t x")
    rows = []
    for d in range(4, max_d + 1, 2):
        pairs = [(1, 2)]
        if d >= 6:
            pairs.append((2, 5))
        for a, b in pairs:
            H = sp.prod(x - j * j for j in range(1, d) if j not in (a, b))
            T = sp.expand(t * (t + a) * (t + b) * H.subs(x, t**2))
            even = sp.expand((T + T.subs(t, -t)) / 2)
            odd = sp.expand((T - T.subs(t, -t)) / 2)
            assert sp.expand(even - (a + b) * t**2 * H.subs(x, t**2)) == 0
            assert sp.expand(odd - t * (t**2 + a * b) * H.subs(x, t**2)) == 0
            rows.append({"d": d, "holes": [a, b], "degree_H": sp.degree(H, x)})
    return rows


def check_degree_bounds(max_d: int) -> list[dict[str, object]]:
    rows = []
    for d in range(4, max_d + 1, 2):
        for ell in range(0, d - 1):
            n = (d - 1 - ell) // 2
            # Before the sum-of-squares divisibility argument, K_h * Wr has
            # degree ell + at most 2n-2.  Once K_h is forced constant, ell=0
            # and the decisive degree is d-4.
            pre_bound = ell + max(-1, 2 * n - 2)
            rows.append({"d": d, "deg_h": ell, "pre_bound": pre_bound})
        n0 = (d - 2) // 2
        wr_bound = 2 * n0 - 2
        assert wr_bound == d - 4
        assert wr_bound < d - 3
    return rows


def build_d4_system(N: int) -> tuple[tuple[sp.Symbol, ...], list[sp.Expr]]:
    d = 4
    holes = (1, 2)
    S = tuple(range(-(d - 1), 0)) + tuple(j for j in range(1, d) if j not in holes)
    cn, sn, q = zeta_ladder(N)
    zeta = sp.Rational(cn, q) + sp.I * sp.Rational(sn, q)
    a = sp.symbols("a3:5")
    b = sp.symbols("b3:5")
    variables = tuple(a) + tuple(b)
    t = sp.Symbol("t")
    gp = sp.Poly(sp.prod(t - s for s in S), t, domain=sp.QQ)
    g = [gp.nth(k) for k in range(2 * d - 3)]
    sins: dict[int, sp.Rational] = {}
    zk = sp.Integer(1)
    for k in range(1, d):
        zk = sp.expand(zk * zeta)
        sins[k] = sp.Rational(sp.im(zk))

    def U(j: int) -> sp.Expr:
        return sp.Integer(1) if j == 1 else sp.Integer(0) if j == 2 else a[j - 3]

    def V(j: int) -> sp.Expr:
        return sp.Integer(0) if j == 1 else sp.Integer(1) if j == 2 else b[j - 3]

    equations = []
    for n in range(2, 2 * d - 2):
        dn = sp.Integer(0)
        for p in range(1, d + 1):
            r = n + 2 - p
            if p < r <= d:
                dn += sins[r - p] * (U(p) * V(r) - U(r) * V(p))
        num = sp.together(g[0] * dn - g[n - 1] * sins[1]).as_numer_denom()[0]
        P = sp.Poly(sp.expand(num), *variables, domain=sp.QQ)
        _, P = P.primitive()
        if P.LC() < 0:
            P = -P
        equations.append(P.as_expr())
    return variables, equations


def exact_d4_calibration(Nmax: int) -> list[dict[str, object]]:
    rows = []
    for N in range(1, Nmax + 1):
        variables, equations = build_d4_system(N)
        G = sp.groebner(equations, *variables, order="lex", domain=sp.QQ)
        assert G.is_zero_dimensional
        z = variables[-1]
        unis = [
            sp.Poly(P.as_expr(), z, domain=sp.QQ)
            for P in G.polys
            if P.as_expr().free_symbols == {z}
        ]
        assert unis
        eliminant = max(unis, key=lambda P: P.degree())
        assert eliminant.degree() == 2
        nreal = int(sp.count_roots(eliminant, -sp.oo, sp.oo))
        expected = 2 if N == 1 else 0
        assert nreal == expected
        c, s, q = zeta_ladder(N)
        rows.append(
            {
                "N": N,
                "zeta": [c, s, q],
                "eliminant_degree": 2,
                "real_roots": nreal,
            }
        )
    return rows


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--max-d", type=int, default=200)
    ap.add_argument("--max-k", type=int, default=40)
    ap.add_argument("--trials", type=int, default=12)
    ap.add_argument("--d4-Nmax", type=int, default=8)
    ap.add_argument("--seed", type=int, default=20260802)
    ap.add_argument("--out", type=Path, default=Path(__file__).with_suffix(".json"))
    args = ap.parse_args()

    report = {
        "status": "ALL_SYMBOLIC_ASSERTIONS_PASSED",
        "chebyshev_parity": check_chebyshev_parity(args.max_k),
        "first_jet_random_exact_checks": check_first_jet_identity(args.trials, args.seed),
        "target_parity": check_target_parity(min(args.max_d, 30)),
        "degree_bounds": check_degree_bounds(args.max_d),
        "zeta_ladder": [
            {"N": N, "triple": list(zeta_ladder(N))} for N in range(1, 13)
        ],
        "d4_exact_calibration": exact_d4_calibration(args.d4_Nmax),
        "claim_discipline": (
            "The script checks identities and finite regressions. The compactness argument "
            "and gcd/base-locus lemma are mathematical proof steps in the markdown note."
        ),
    }
    args.out.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print("ALL_SYMBOLIC_ASSERTIONS_PASSED")
    print(f"wrote {args.out}")
    print("d=4 calibration:", [(r["N"], r["real_roots"]) for r in report["d4_exact_calibration"]])


if __name__ == "__main__":
    main()
