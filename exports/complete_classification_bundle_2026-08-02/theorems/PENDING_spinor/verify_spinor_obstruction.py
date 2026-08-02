#!/usr/bin/env python3
"""Exact arithmetic verifier for the spinor-integrality obstruction.

Mathematical claim checked here
-------------------------------
For even d, a hypothetical rank-one phase-retrievable frame with m=4d-6
forces an actual half-spinor bundle S^+ over CP^{d-2} whose rational K-class is

    Theta_d(mu) = 2^(d-4) (1+mu)^(d/2) (1+mu/2)^(-d)
                  mod mu^(d-1),

where K^0(CP^{d-2}) = Z[mu]/(mu^(d-1)).  Hence every coefficient in the
integral basis 1,mu,...,mu^(d-2) must be an integer.

When d-2 is a power of two, the top coefficient is half-integral.  This
script verifies the exact coefficient formula, the 2-adic lemma, and a wide
range of dimensions using fractions only.
"""
from __future__ import annotations

import argparse
import json
from fractions import Fraction
from math import comb
from pathlib import Path
from typing import Dict, List


def v2(n: int) -> int:
    if n == 0:
        raise ValueError("v2(0) is not used")
    n = abs(n)
    c = 0
    while n % 2 == 0:
        n //= 2
        c += 1
    return c


def is_power_of_two(n: int) -> bool:
    return n > 0 and (n & (n - 1)) == 0


def theta_coefficients(d: int) -> List[Fraction]:
    """Return coefficients of Theta_d through mu^(d-2), exactly.

    Theta_d = 2^(d-4) (1+mu)^(d/2) (1+mu/2)^(-d).
    """
    if d < 4 or d % 2:
        raise ValueError("d must be even and at least 4")
    N = d - 2
    out = [Fraction(0) for _ in range(N + 1)]
    for a in range(d // 2 + 1):
        pa = comb(d // 2, a)
        for b in range(N - a + 1):
            # (1+x)^(-d) coefficient: (-1)^b C(d+b-1,b)
            qb = Fraction(((-1) ** b) * comb(d + b - 1, b), 2**b)
            out[a + b] += Fraction(2 ** (d - 4) * pa) * qb
    return out


def top_coefficient_direct(d: int) -> Fraction:
    return theta_coefficients(d)[d - 2]


def top_coefficient_sum_formula(d: int) -> Fraction:
    """Closed finite sum for [mu^(d-2)] Theta_d."""
    if d < 4 or d % 2:
        raise ValueError("d must be even and at least 4")
    n = d - 2
    total = Fraction(0)
    for a in range(d // 2 + 1):
        b = n - a
        if b < 0:
            continue
        total += (
            Fraction(2 ** (d - 4) * comb(d // 2, a))
            * Fraction(((-1) ** b) * comb(d + b - 1, b), 2**b)
        )
    return total


def fractional_pair(d: int) -> Dict[str, int | str]:
    """The only potentially nonintegral a=0,1 terms for n=d-2."""
    n = d - 2
    if n % 2:
        raise ValueError("n must be even")
    A = comb(2 * n + 1, n)
    B = comb(2 * n, n - 1)
    pair = Fraction(A - d * B, 4)
    return {
        "n": n,
        "A": A,
        "B": B,
        "v2_A": v2(A),
        "v2_B": v2(B),
        "v2_dB": v2(d * B),
        "fractional_pair": str(pair),
        "fractional_pair_mod_Z": str(pair - (pair.numerator // pair.denominator)),
    }


def all_integral(coeffs: List[Fraction]) -> bool:
    return all(c.denominator == 1 for c in coeffs)


def row(d: int) -> Dict[str, object]:
    coeffs = theta_coefficients(d)
    bad = [i for i, c in enumerate(coeffs) if c.denominator != 1]
    top = coeffs[-1]
    n = d - 2
    return {
        "d": d,
        "n=d-2": n,
        "n_power_of_two": is_power_of_two(n),
        "all_coefficients_integral": all_integral(coeffs),
        "nonintegral_indices": bad,
        "top_coefficient": str(top),
        "top_denominator": top.denominator,
        "coefficients": [str(c) for c in coeffs],
    }


def verify_symbolic(max_expand_d: int, max_power_s: int) -> Dict[str, object]:
    # 1. Direct convolution and finite-sum formula agree.
    checked_even = []
    for d in range(4, max_expand_d + 1, 2):
        x = top_coefficient_direct(d)
        y = top_coefficient_sum_formula(d)
        assert x == y, (d, x, y)
        checked_even.append(d)

    # 2. In the power-of-two sequence n=2^s, the top coefficient is half-integral.
    power_rows = []
    for s in range(1, max_power_s + 1):
        n = 1 << s
        d = n + 2
        A = comb(2 * n + 1, n)
        B = comb(2 * n, n - 1)
        C = comb(2 * n, n)

        # Kummer: adding n+n has exactly one carry for n=2^s.
        assert v2(C) == 1, (s, n, v2(C))
        assert Fraction(2 * n + 1, n + 1) * C == A
        assert Fraction(n, n + 1) * C == B
        assert v2(A) == 1
        assert v2(d * B) >= 4

        pair = Fraction(A - d * B, 4)
        assert pair.denominator == 2, (d, pair)

        # For dimensions small enough to expand, compare with the actual top coefficient.
        expanded_top = None
        if d <= max_expand_d:
            top = top_coefficient_direct(d)
            assert (top - pair).denominator == 1, (d, top, pair)
            assert top.denominator == 2, (d, top)
            expanded_top = str(top)

        power_rows.append({
            "s": s,
            "d": d,
            "n": n,
            "v2_central_binomial": v2(C),
            "v2_A": v2(A),
            "v2_dB": v2(d * B),
            "fractional_pair_mod_Z": "1/2",
            "expanded_top_coefficient": expanded_top,
        })

    # 3. Empirical exact scan: through max_expand_d, nonintegrality occurs exactly
    #    when d-2 is a power of two.  This scan is evidence for sharpness of the
    #    chosen coefficient; the theorem only needs the forward implication.
    scan = []
    for d in checked_even:
        coeffs = theta_coefficients(d)
        nonintegral = not all_integral(coeffs)
        expected = is_power_of_two(d - 2)
        assert nonintegral == expected, (d, nonintegral, expected)
        scan.append({
            "d": d,
            "d_minus_2_power_of_two": expected,
            "integral_K_class": not nonintegral,
            "top_coefficient": str(coeffs[-1]),
        })

    return {
        "status": "EXACT-PASS",
        "max_expanded_even_dimension": max_expand_d,
        "max_power_s": max_power_s,
        "power_sequence_checks": power_rows,
        "empirical_integrality_scan": scan,
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-expand-d", type=int, default=128)
    parser.add_argument("--max-power-s", type=int, default=12)
    parser.add_argument(
        "--json",
        type=Path,
        default=Path("/mnt/data/spinor_integrality_breakthrough_2026-08-02/spinor_obstruction_table.json"),
    )
    args = parser.parse_args()
    if args.max_expand_d % 2:
        args.max_expand_d -= 1
    result = verify_symbolic(args.max_expand_d, args.max_power_s)

    featured = [4, 6, 8, 10, 12, 14, 16, 18, 34]
    result["featured_dimensions"] = [row(d) for d in featured]
    result["fractional_pair_examples"] = [
        fractional_pair(d) for d in [4, 6, 10, 18, 34]
    ]
    args.json.parent.mkdir(parents=True, exist_ok=True)
    args.json.write_text(json.dumps(result, indent=2), encoding="utf-8")

    print("EXACT-PASS")
    print("Theta_d coefficients checked by Fraction arithmetic")
    print(f"full expansions: every even d=4,...,{args.max_expand_d}")
    print(f"2-adic power sequence: d=2^s+2 for s=1,...,{args.max_power_s}")
    print()
    print(" d   d-2 pow2?   all integral?   top coefficient")
    for d in featured:
        r = row(d)
        print(
            f"{d:2d}   {str(r['n_power_of_two']):>10s}   "
            f"{str(r['all_coefficients_integral']):>13s}   {r['top_coefficient']}"
        )
    print()
    for d in [4, 6, 10, 18, 34]:
        fp = fractional_pair(d)
        print(
            f"d={d}: v2(A)={fp['v2_A']}, v2(dB)={fp['v2_dB']}, "
            f"fractional part={fp['fractional_pair_mod_Z']}"
        )
    print("wrote", args.json)


if __name__ == "__main__":
    main()
