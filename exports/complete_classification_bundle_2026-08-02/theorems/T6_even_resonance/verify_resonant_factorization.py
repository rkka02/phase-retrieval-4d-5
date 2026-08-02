#!/usr/bin/env python3
"""Exact checks for the resonant first-jet identities used in Theorem E.

This script is not the proof by itself.  It independently checks, over QQ,
that the coefficient definition using Chebyshev U-polynomials agrees with the
closed factorization

 d/dc [ W_c(H P(t^2), H Q(t^2)) / sin(phi) ]_{c=0}
   = 2 t^2 H(i t) H(-i t) Wr(P,Q)(-t^2),

where c=cos(phi).  It also checks the target factorization for the symmetric
root set with two omitted positive points.
"""
from __future__ import annotations
import argparse, json, random
from pathlib import Path
import sympy as sp

t, x, c = sp.symbols('t x c')


def coeff(poly: sp.Expr, k: int) -> sp.Expr:
    return sp.Poly(sp.expand(poly), t).nth(k)


def normalized_qwronski_derivative(U: sp.Expr, V: sp.Expr, D: int) -> sp.Expr:
    """Derivative at c=0 from sum U_{q-p-1}(c) p_pq t^(p+q-2)."""
    u = [coeff(U, j) for j in range(D + 1)]
    v = [coeff(V, j) for j in range(D + 1)]
    out = sp.Integer(0)
    for p in range(1, D + 2):
        for q in range(p + 1, D + 2):
            pl = u[p - 1] * v[q - 1] - u[q - 1] * v[p - 1]
            deriv = sp.diff(sp.chebyshevu(q - p - 1, c), c).subs(c, 0)
            out += deriv * pl * t ** (p + q - 2)
    return sp.expand(out)


def closed_factorization(H: sp.Expr, P: sp.Expr, Q: sp.Expr) -> sp.Expr:
    wr = sp.expand(P * sp.diff(Q, x) - sp.diff(P, x) * Q)
    return sp.expand(2 * t**2 * H.subs(t, sp.I*t) * H.subs(t, -sp.I*t) * wr.subs(x, -t**2))


def random_poly(var: sp.Symbol, degree: int, rng: random.Random) -> sp.Expr:
    co = [rng.randint(-5, 5) for _ in range(degree + 1)]
    if co[-1] == 0:
        co[-1] = rng.choice([-3, -2, -1, 1, 2, 3])
    return sp.expand(sum(co[j] * var**j for j in range(degree + 1)))


def target_check(D: int, a: int, b: int) -> dict:
    roots = list(range(1, D + 1))
    E = sp.prod(x - k*k for k in roots if k not in (a, b))
    g = sp.prod(t + k for k in roots) * sp.prod(t - k for k in roots if k not in (a, b))
    expected = sp.expand((t + a) * (t + b) * E.subs(x, t*t))
    assert sp.expand(g - expected) == 0
    odd_part = sp.expand((g - g.subs(t, -t)) / 2)
    assert sp.expand(odd_part - (a + b) * t * E.subs(x, t*t)) == 0
    g1 = sp.Poly(g, t).nth(1)
    assert g1 == (a + b) * E.subs(x, 0)
    return {
        'D': D,
        'a': a,
        'b': b,
        'degree_E': int(sp.degree(E, x)),
        'g1': str(g1),
        'E0': str(E.subs(x, 0)),
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument('--trials', type=int, default=24)
    ap.add_argument('--seed', type=int, default=20260802)
    ap.add_argument('--out', type=Path)
    args = ap.parse_args()
    rng = random.Random(args.seed)
    checks = []
    for trial in range(args.trials):
        h = rng.randint(0, 5)
        r = rng.randint(1, 5)
        H = random_poly(t, h, rng)
        P = random_poly(x, r, rng)
        Q = random_poly(x, max(0, r - rng.randint(0, 1)), rng)
        if sp.expand(P * sp.diff(Q, x) - sp.diff(P, x) * Q) == 0:
            Q += 1
        U = sp.expand(H * P.subs(x, t*t))
        V = sp.expand(H * Q.subs(x, t*t))
        D = max(int(sp.degree(U, t)), int(sp.degree(V, t)))
        lhs = normalized_qwronski_derivative(U, V, D)
        rhs = closed_factorization(H, P, Q)
        assert sp.expand(lhs - rhs) == 0
        checks.append({'trial': trial, 'deg_H': h, 'max_deg_PQ': r, 'D': D})

    targets = [target_check(D, 2, 5) for D in (5, 7, 9, 11, 13)]
    targets.insert(0, target_check(3, 2, 3))
    report = {
        'status': 'EXACT_IDENTITY_CHECK_PASSED',
        'seed': args.seed,
        'trials': args.trials,
        'factorization_checks': checks,
        'target_checks': targets,
    }
    text = json.dumps(report, indent=2) + '\n'
    if args.out:
        args.out.write_text(text, encoding='utf-8')
    print(text, end='')


if __name__ == '__main__':
    main()
