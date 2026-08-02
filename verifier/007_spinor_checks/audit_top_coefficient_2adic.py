#!/usr/bin/env python3
"""Independent 2-adic audit of the top K-theory coefficient.

This file does not import the main verifier.  It uses:

    v2(n!) = n - s_2(n)

and the isolated potentially fractional pair

    (A-dB)/4,
    A = C(2n+1,n), B = C(2n,n-1), n=d-2.

For n=2^s it proves/checks v2(A)=1 and v2(dB)>=4, hence
v2(A-dB)=1 and the pair has denominator exactly 2.
"""
from __future__ import annotations

import argparse
import json
from fractions import Fraction
from math import comb
from pathlib import Path
from typing import Dict, List


def v2_int(n: int) -> int:
    if n == 0:
        raise ValueError("v2(0) is undefined")
    n = abs(n)
    return (n & -n).bit_length() - 1


def v2_factorial(n: int) -> int:
    if n < 0:
        raise ValueError("factorial input must be nonnegative")
    return n - n.bit_count()


def v2_binomial(n: int, k: int) -> int:
    if not 0 <= k <= n:
        raise ValueError("invalid binomial indices")
    return v2_factorial(n) - v2_factorial(k) - v2_factorial(n - k)


def top_single_sum(d: int) -> Fraction:
    """Single-sum top coefficient, independently implemented."""
    if d < 4 or d % 2:
        raise ValueError("d must be even and at least 4")
    n = d - 2
    total = Fraction(0)
    for a in range(d // 2 + 1):
        b = n - a
        total += (
            Fraction(2 ** (d - 4) * comb(d // 2, a))
            * Fraction(((-1) ** b) * comb(d + b - 1, b), 2**b)
        )
    return total


def symbolic_row(s: int) -> Dict[str, int]:
    n = 1 << s
    d = n + 2

    # C = binom(2n,n)
    v2_C = v2_binomial(2 * n, n)

    # A=((2n+1)/(n+1)) C; both extra factors are odd.
    v2_A = v2_C + v2_int(2 * n + 1) - v2_int(n + 1)

    # B=(n/(n+1)) C.
    v2_B = v2_C + v2_int(n) - v2_int(n + 1)
    v2_d = v2_int(d)
    v2_dB = v2_d + v2_B

    assert v2_C == 1
    assert v2_A == 1
    assert v2_B == s + 1
    assert v2_dB >= 4
    # Unequal valuations imply valuation of the difference is the smaller one.
    v2_difference = min(v2_A, v2_dB)
    assert v2_difference == 1

    return {
        "s": s,
        "d": d,
        "n": n,
        "v2_C_by_Legendre": v2_C,
        "v2_A": v2_A,
        "v2_B": v2_B,
        "v2_d": v2_d,
        "v2_dB": v2_dB,
        "v2_A_minus_dB": v2_difference,
        "pair_denominator": 2,
    }


def exact_row(s: int, include_top: bool) -> Dict[str, object]:
    n = 1 << s
    d = n + 2
    C = comb(2 * n, n)
    A = comb(2 * n + 1, n)
    B = comb(2 * n, n - 1)

    assert v2_int(C) == v2_binomial(2 * n, n) == 1
    assert Fraction(2 * n + 1, n + 1) * C == A
    assert Fraction(n, n + 1) * C == B
    assert v2_int(A) == 1
    assert v2_int(d * B) >= 4
    assert v2_int(A - d * B) == 1

    pair = Fraction(A - d * B, 4)
    assert pair.denominator == 2

    top = None
    integer_remainder = None
    if include_top:
        top_value = top_single_sum(d)
        remainder = top_value - pair
        assert remainder.denominator == 1
        assert top_value.denominator == 2
        top = str(top_value)
        integer_remainder = str(remainder)

    return {
        "s": s,
        "d": d,
        "n": n,
        "v2_C_exact": v2_int(C),
        "v2_A_exact": v2_int(A),
        "v2_B_exact": v2_int(B),
        "v2_dB_exact": v2_int(d * B),
        "v2_A_minus_dB_exact": v2_int(A - d * B),
        "pair": str(pair),
        "pair_mod_Z": str(pair - (pair.numerator // pair.denominator)),
        "top_coefficient": top,
        "top_minus_pair": integer_remainder,
    }


def verify(max_exact_s: int, max_symbolic_s: int, max_top_s: int) -> Dict[str, object]:
    symbolic: List[Dict[str, int]] = []
    for s in range(1, max_symbolic_s + 1):
        symbolic.append(symbolic_row(s))

    exact: List[Dict[str, object]] = []
    for s in range(1, max_exact_s + 1):
        row = exact_row(s, include_top=(s <= max_top_s))
        sym = symbolic[s - 1]
        assert row["v2_A_exact"] == sym["v2_A"]
        assert row["v2_B_exact"] == sym["v2_B"]
        assert row["v2_dB_exact"] == sym["v2_dB"]
        assert row["v2_A_minus_dB_exact"] == sym["v2_A_minus_dB"]
        exact.append(row)

    return {
        "status": "INDEPENDENT-2ADIC-PASS",
        "method": "Legendre digit-sum valuation plus independent exact binomial checks",
        "max_symbolic_s": max_symbolic_s,
        "max_exact_s": max_exact_s,
        "max_full_top_coefficient_s": max_top_s,
        "symbolic_rows": symbolic,
        "exact_rows": exact,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-exact-s", type=int, default=12)
    parser.add_argument("--max-symbolic-s", type=int, default=64)
    parser.add_argument("--max-top-s", type=int, default=6)
    parser.add_argument("--json", type=Path, default=Path("two_adic_audit_report.json"))
    args = parser.parse_args()

    if args.max_symbolic_s < args.max_exact_s:
        raise ValueError("max-symbolic-s must be at least max-exact-s")
    if args.max_top_s > args.max_exact_s:
        raise ValueError("max-top-s must not exceed max-exact-s")

    report = verify(args.max_exact_s, args.max_symbolic_s, args.max_top_s)
    args.json.parent.mkdir(parents=True, exist_ok=True)
    args.json.write_text(json.dumps(report, indent=2), encoding="utf-8")

    print("INDEPENDENT-2ADIC-PASS")
    print(
        "Legendre/Kummer symbolic valuations checked for s=1,...,",
        args.max_symbolic_s,
        sep="",
    )
    print("exact binomial identities checked for s=1,...,", args.max_exact_s, sep="")
    print()
    for row in report["exact_rows"][:6]:
        print(
            f"d={row['d']}: v2(A)={row['v2_A_exact']}, "
            f"v2(dB)={row['v2_dB_exact']}, "
            f"v2(A-dB)={row['v2_A_minus_dB_exact']}, "
            f"top={row['top_coefficient']}"
        )
    print("wrote", args.json)


if __name__ == "__main__":
    main()
