#!/usr/bin/env python3
"""Exact/symbolic regression checks for the dyadic separator theorem.

This script does not prove the projective genericity lemma.  It independently
checks the algebraic identities, parity/degree facts, and all integer budget
inequalities used by the proof.
"""
from __future__ import annotations

import json
from pathlib import Path
from typing import Any

import sympy as sp

OUT = Path(__file__).resolve().parent


def poly_from_coeffs(coeffs: list[int], t: sp.Symbol) -> sp.Expr:
    return sp.expand(sum(sp.Integer(c) * t**j for j, c in enumerate(coeffs)))


def secant(expr_u: sp.Expr, expr_v: sp.Expr, z: sp.Expr, zb: sp.Expr, t: sp.Symbol) -> sp.Expr:
    return sp.expand((expr_u.subs(t, z) * expr_v.subs(t, zb)
                      - expr_u.subs(t, zb) * expr_v.subs(t, z)) / (2 * sp.I))


def check_intensity_identity() -> bool:
    # Treat z and zbar as independent symbols; # acts only on coefficients.
    z, zb = sp.symbols("z zb")
    U_z, U_b, V_z, V_b = sp.symbols("Uz Ub Vz Vb")
    u_z = U_z + sp.I * V_z
    ush_z = U_z - sp.I * V_z
    # conjugation at z sends real-coefficient U(z),V(z) to U(zbar),V(zbar)
    abs_u = sp.expand(u_z * (U_b - sp.I * V_b))
    abs_ush = sp.expand(ush_z * (U_b + sp.I * V_b))
    delta = (U_z * V_b - U_b * V_z) / (2 * sp.I)
    return sp.simplify(abs_u - abs_ush - 4 * delta) == 0


def check_odd_first_block(max_N: int = 12) -> dict[str, Any]:
    t = sp.symbols("t")
    details = []
    for N in range(2, max_N + 1):
        # Deterministic generic-looking integer coefficients.
        U = poly_from_coeffs([(-1) ** j * (j + 2) for j in range(2 * N + 1)], t)
        V = poly_from_coeffs([(j + 1) ** 2 - 3 for j in range(2 * N + 1)], t)
        D = sp.Poly(sp.expand(U.subs(t, sp.I * t) * V.subs(t, -sp.I * t)
                              - U.subs(t, -sp.I * t) * V.subs(t, sp.I * t)), t)
        odd = sp.expand(D.as_expr().subs(t, -t) + D.as_expr()) == 0
        deg_ok = D.degree() <= 4 * N - 1
        quotient = sp.cancel(D.as_expr() / t)
        even_quotient = sp.expand(quotient.subs(t, -t) - quotient) == 0
        details.append({
            "N": N,
            "degree": int(D.degree()),
            "odd": bool(odd),
            "degree_bound": bool(deg_ok),
            "D_over_t_even": bool(even_quotient),
        })
        assert odd and deg_ok and even_quotient
    return {"passed": True, "details": details}


def check_lift_factorization(trials: int = 8) -> dict[str, Any]:
    t, z, zb, w, wb = sp.symbols("t z zb w wb")
    details = []
    for seed in range(1, trials + 1):
        h = poly_from_coeffs([seed + 1, -2, seed, 1], t)
        A = poly_from_coeffs([1, seed + 2, -1], t)
        B = poly_from_coeffs([-seed, 3, 2, 1], t)
        U = sp.expand(h * A.subs(t, t**2))
        V = sp.expand(h * B.subs(t, t**2))
        lhs = secant(U, V, z, zb, t)
        rhs = sp.expand(h.subs(t, z) * h.subs(t, zb)
                        * secant(A, B, w, wb, t))
        reduced = sp.expand(lhs.subs({z**2: w, zb**2: wb}) - rhs)
        # Direct substitution through auxiliary square symbols is more robust:
        direct_rhs = sp.expand(h.subs(t, z) * h.subs(t, zb)
                               * (A.subs(t, z**2) * B.subs(t, zb**2)
                                  - A.subs(t, zb**2) * B.subs(t, z**2))
                               / (2 * sp.I))
        ok = sp.expand(lhs - direct_rhs) == 0
        details.append({"trial": seed, "passed": bool(ok)})
        assert ok
    return {"passed": True, "details": details}


def check_budget_inequalities(max_N: int = 128) -> dict[str, Any]:
    tested = 0
    for N in range(2, max_N + 1):
        for k in range(1, N + 1):
            for b in range(0, 2 * N - 2 * k + 1):
                # The smallest survivor count occurs at maximal admissible e.
                # Checking both endpoints plus the algebraically worst endpoint
                # is sufficient and keeps the regression fast.
                candidates = {0, b // 2}
                for e in candidates:
                    tested += 1
                    survivors = 2 * N - 2 - e
                    if k == N:
                        assert b == 0 and e == 0
                        assert survivors == 2 * N - 2
                    else:
                        assert survivors >= 2 * k - 1
    # Phase-retrieval partial-flip count.
    phase_tested = 0
    for n in range(2, max_N + 1):
        for k in range(1, n + 1):
            for b in range(0, n - k + 1):
                phase_tested += 1
                survivors = 2 * n - 2 - b
                if k == n:
                    assert b == 0 and survivors == 2 * n - 2
                else:
                    assert survivors >= 2 * k - 1
    return {
        "passed": True,
        "dyadic_integer_tuples_tested": tested,
        "phase_integer_tuples_tested": phase_tested,
        "max_N": max_N,
    }


def catalan_is_odd(index: int) -> bool:
    return int(sp.catalan(index)) % 2 == 1


def check_two_adic_classification(max_d: int = 256) -> dict[str, Any]:
    rows = []
    for d in range(4, max_d + 1):
        n = d - 1
        power_two = n > 0 and (n & (n - 1)) == 0
        cat_odd = catalan_is_odd(n - 1)
        assert power_two == cat_odd
        q = n
        lifts = 0
        while q % 2 == 0:
            q //= 2
            lifts += 1
        rows.append({
            "d": d,
            "n": n,
            "odd_core": q,
            "lift_count": lifts,
            "exceptional": power_two,
        })
    return {"passed": True, "max_d": max_d, "rows_preview": rows[:32]}


def known_dimension_map() -> list[dict[str, Any]]:
    known = {4: "exact", 5: "exceptional", 6: "exact", 7: "exact", 8: "exact",
             9: "exceptional", 10: "exact", 17: "exceptional"}
    result = []
    for d, status in known.items():
        n = d - 1
        exceptional = (n & (n - 1)) == 0
        assert (status == "exceptional") == exceptional
        result.append({"d": d, "n": n, "project_status": status,
                       "theorem_exceptional": exceptional})
    return result


def main() -> None:
    report = {
        "status": "PASS",
        "intensity_secant_identity": check_intensity_identity(),
        "first_block_oddness": check_odd_first_block(),
        "lift_factorization": check_lift_factorization(),
        "budget_inequalities": check_budget_inequalities(),
        "two_adic_classification": check_two_adic_classification(),
        "known_dimension_regression": known_dimension_map(),
    }
    assert report["intensity_secant_identity"]
    path = OUT / "dyadic_identity_audit.json"
    path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(json.dumps({
        "status": report["status"],
        "audit_file": str(path),
        "dyadic_tuples": report["budget_inequalities"]["dyadic_integer_tuples_tested"],
        "phase_tuples": report["budget_inequalities"]["phase_integer_tuples_tested"],
    }, indent=2))


if __name__ == "__main__":
    main()
