#!/usr/bin/env python3
"""Exact symbolic/combinatorial audit for the squaring-lift theorem.

Project convention:
    ell_z^(k)(p) = sum_{0<=r<s<=k} Im(z^r conjugate(z)^s) p_{r+1,s+1}.

The script checks the algebraic identities and all integer inequalities used in
SQUARING_LIFT_AND_CLASSIFICATION.md.  It does not call a numerical optimizer.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
from typing import Iterable

import sympy as sp


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def ell_basis_polynomial(r: int, s: int, x: sp.Symbol, y: sp.Symbol) -> sp.Expr:
    """Im(z^r zbar^s) as an exact polynomial in x,y."""
    z = x + sp.I * y
    zb = x - sp.I * y
    return sp.expand((z**r * zb**s - zb**r * z**s) / (2 * sp.I))


def coefficient_rank(polys: Iterable[sp.Expr], x: sp.Symbol, y: sp.Symbol) -> int:
    polys = [sp.Poly(sp.expand(p), x, y, domain=sp.QQ) for p in polys]
    mons = sorted({mon for p in polys for mon, _ in p.terms()})
    mat = sp.Matrix([[p.coeff_monomial(mon) for mon in mons] for p in polys])
    return int(mat.rank())


def audit_span(max_k: int) -> list[dict[str, int | bool]]:
    x, y = sp.symbols("x y", real=True)
    rows = []
    for k in range(1, max_k + 1):
        polys = [ell_basis_polynomial(r, s, x, y) for r in range(k + 1) for s in range(r + 1, k + 1)]
        expected = k * (k + 1) // 2
        rank = coefficient_rank(polys, x, y)
        rows.append({"k": k, "number_of_forms": expected, "coefficient_rank": rank, "pass": rank == expected})
    return rows


def audit_imaginary_axis(max_D: int) -> list[dict[str, int | bool]]:
    """Check ell_{is}/s is a polynomial in u=s^2 of degree <=2D-3 and
    that its coefficient forms have rank 2D-2 for d=2D-1.
    """
    rows = []
    for D in range(2, max_D + 1):
        d = 2 * D - 1
        exponents = sorted({r + s for r in range(d) for s in range(r + 1, d) if (r + s) % 2 == 1})
        odd_expected = list(range(1, 4 * D - 4, 2))  # 1,...,4D-5
        # Matrix: rows are odd exponents, columns are Pluecker coordinates.
        pairs = [(r, s) for r in range(d) for s in range(r + 1, d)]
        M = []
        for e in odd_expected:
            row = []
            for r, s in pairs:
                if r + s != e:
                    row.append(0)
                else:
                    coeff = sp.im((sp.I**r) * ((-sp.I) ** s))
                    row.append(int(coeff))
            M.append(row)
        rank = int(sp.Matrix(M).rank())
        rows.append(
            {
                "D": D,
                "d": d,
                "odd_exponents_count": len(exponents),
                "expected_count": 2 * D - 2,
                "max_degree_after_divide_by_s_in_u": (max(exponents) - 1) // 2,
                "expected_max_degree": 2 * D - 3,
                "coefficient_form_rank": rank,
                "pass": exponents == odd_expected and rank == 2 * D - 2,
            }
        )
    return rows


def poly_eval(coeffs: list[int], z: sp.Expr) -> sp.Expr:
    return sp.expand(sum(sp.Integer(c) * z**j for j, c in enumerate(coeffs)))


def exact_imag(expr: sp.Expr) -> sp.Expr:
    return sp.simplify(sp.expand_complex(expr).as_real_imag()[1])


def audit_factor_identity() -> list[dict[str, object]]:
    """Verify
        ell_z(F h(t^2), F k(t^2)) = |F(z)|^2 ell_{z^2}(h,k)
    for several exact rational-complex tests of varying degrees.
    """
    tests = [
        ([1, 2], [1, -1], [2, 3], sp.Rational(2, 3) + sp.I * sp.Rational(5, 7)),
        ([2, -3, 1], [1, 0, 2], [-2, 1], sp.Rational(-4, 5) + sp.I * sp.Rational(7, 6)),
        ([1, 1, -2, 1], [3, -1, 2, 1], [1, 4, -1], sp.Rational(3, 8) - sp.I * sp.Rational(11, 9)),
        ([3, 0, 2], [2, -3, 0, 1], [-1, 2, 3, -2], sp.Rational(-5, 4) - sp.I * sp.Rational(2, 7)),
    ]
    out = []
    for idx, (fc, hc, kc, z) in enumerate(tests):
        Fz = poly_eval(fc, z)
        hz2 = poly_eval(hc, z**2)
        kz2 = poly_eval(kc, z**2)
        U = sp.expand(Fz * hz2)
        V = sp.expand(Fz * kz2)
        lhs = exact_imag(U * sp.conjugate(V))
        rhs = sp.simplify(Fz * sp.conjugate(Fz) * exact_imag(hz2 * sp.conjugate(kz2)))
        diff = sp.simplify(lhs - rhs)
        out.append({"test": idx, "difference": str(diff), "pass": diff == 0})
    return out


def audit_first_jet_identity() -> list[dict[str, object]]:
    """Exact audit of the half-turn first-jet identity.

    For a=c t+i t+O(c^2), b=c t-i t+O(c^2), and
      U=F h(t^2), V=F k(t^2),
    differentiate the normalized multiplicative Wronskian at c=0 and compare
    with -2 t F(it)F(-it) Wr(h,k)(-t^2).
    """
    t = sp.symbols("t", real=True)
    tests = [
        ([1, 2], [1, -1], [2, 3]),
        ([2, -3, 1], [1, 0, 2], [-2, 1]),
        ([1, 1, -2], [3, -1, 2], [1, 4, -1]),
    ]
    out = []
    for idx, (fc, hc, kc) in enumerate(tests):
        x = sp.symbols("x")
        F = sum(sp.Integer(c) * x**j for j, c in enumerate(fc))
        h = sum(sp.Integer(c) * x**j for j, c in enumerate(hc))
        k = sum(sp.Integer(c) * x**j for j, c in enumerate(kc))
        U = sp.expand(F * h.subs(x, x**2))
        V = sp.expand(F * k.subs(x, x**2))
        Up, Vp = sp.diff(U, x), sp.diff(V, x)
        a, b = sp.I * t, -sp.I * t
        # derivative of numerator under da/dc=db/dc=t
        dnum = sp.expand(
            t * Up.subs(x, a) * V.subs(x, b)
            + t * U.subs(x, a) * Vp.subs(x, b)
            - t * Vp.subs(x, a) * U.subs(x, b)
            - t * V.subs(x, a) * Up.subs(x, b)
        )
        lhs = sp.simplify(dnum / (2 * sp.I * t))
        wr = sp.expand(h * sp.diff(k, x) - sp.diff(h, x) * k)
        rhs = sp.expand(-2 * t * F.subs(x, sp.I * t) * F.subs(x, -sp.I * t) * wr.subs(x, -t**2))
        diff = sp.simplify(sp.expand(lhs - rhs))
        out.append({"test": idx, "difference": str(diff), "pass": diff == 0})
    return out


def audit_counting(max_D: int) -> dict[str, object]:
    failures = []
    tested = 0
    for D in range(2, max_D + 1):
        M = 2 * D - 4
        for f in range(0, 2 * D - 1):
            for q in range(1, D):
                if f + 2 * q > 2 * D - 2:
                    continue
                for r in range(0, f // 2 + 1):
                    tested += 1
                    if q <= D - 2:
                        lhs = M - r
                        rhs = D + q - 3
                        if lhs < rhs:
                            failures.append({"D": D, "degF": f, "q": q, "absorbed": r, "remaining": lhs, "required": rhs})
                    else:
                        if not (q == D - 1 and f == 0 and r == 0):
                            failures.append({"D": D, "degF": f, "q": q, "absorbed": r, "reason": "top-degree case not forced constant"})
    return {"max_D": max_D, "tested_integer_cases": tested, "failures": failures, "pass": not failures}


def is_power_of_two(n: int) -> bool:
    return n > 0 and n & (n - 1) == 0


def reaches_even_base(d: int) -> tuple[bool, list[int]]:
    path = [d]
    while d % 2 == 1 and d > 2:
        d = (d + 1) // 2
        path.append(d)
    return d >= 4 and d % 2 == 0, path


def audit_dimension_classification(max_d: int) -> dict[str, object]:
    mismatches = []
    paths = {}
    for d in range(4, max_d + 1):
        reached, path = reaches_even_base(d)
        predicted = not is_power_of_two(d - 1)
        if reached != predicted:
            mismatches.append({"d": d, "reached_even": reached, "predicted_nonblocked": predicted, "path": path})
        if d <= 40:
            paths[str(d)] = path
    return {"max_d": max_d, "mismatches": mismatches, "sample_paths": paths, "pass": not mismatches}


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", type=Path, default=Path(__file__).with_name("audit_report.json"))
    ap.add_argument("--max-k", type=int, default=10)
    ap.add_argument("--max-D", type=int, default=80)
    ap.add_argument("--max-d", type=int, default=2000)
    args = ap.parse_args()

    report = {
        "title": "Exact audit of the squaring-lift and architecture-classification theorem",
        "convention": "project CONVENTION.md; 0-based polynomial exponents in code",
        "span_audit": audit_span(args.max_k),
        "imaginary_axis_audit": audit_imaginary_axis(min(args.max_D, 20)),
        "factor_identity_audit": audit_factor_identity(),
        "half_turn_first_jet_audit": audit_first_jet_identity(),
        "degree_and_root_budget_audit": audit_counting(args.max_D),
        "dimension_classification_audit": audit_dimension_classification(args.max_d),
    }
    report["all_assertions_passed"] = (
        all(row["pass"] for row in report["span_audit"])
        and all(row["pass"] for row in report["imaginary_axis_audit"])
        and all(row["pass"] for row in report["factor_identity_audit"])
        and all(row["pass"] for row in report["half_turn_first_jet_audit"])
        and report["degree_and_root_budget_audit"]["pass"]
        and report["dimension_classification_audit"]["pass"]
    )
    args.out.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    manifest = {
        "script": str(Path(__file__).name),
        "script_sha256": sha256(Path(__file__)),
        "report": str(args.out.name),
        "report_sha256": sha256(args.out),
        "all_assertions_passed": report["all_assertions_passed"],
    }
    mpath = args.out.with_name("audit_manifest.json")
    mpath.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"report": str(args.out), "manifest": str(mpath), "all_assertions_passed": report["all_assertions_passed"]}, indent=2))
    if not report["all_assertions_passed"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
