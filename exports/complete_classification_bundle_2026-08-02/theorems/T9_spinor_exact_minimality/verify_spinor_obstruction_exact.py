#!/usr/bin/env python3
"""Exact verifier for the general rank-one half-spinor obstruction.

No floating-point arithmetic is used.

The verifier reconstructs the same rational K-class in three independent ways:

(1) Direct mu-series:
      Theta_d = 2^(d-4) (1+mu)^(d/2) (1+mu/2)^(-d).

(2) Stable-spinor inversion:
      2 Sigma(E) = L^(-d/2) (1+L)^d,
      S^+(eta)   = 2^(2d-5) Sigma(E)^(-1).

(3) Chern character:
      ch(Theta_d) = 2^(d-4) cosh(h/2)^(-d),
      h = log(1+mu).

It also checks the dimension/rank ledger, the direct top-coefficient formula,
and the 2-adic half-integrality for d=2^s+2.
"""
from __future__ import annotations

import argparse
import json
from fractions import Fraction
from math import comb, factorial
from pathlib import Path
from typing import Dict, Iterable, List, Sequence

Poly = List[Fraction]


def q(x: int | Fraction, y: int = 1) -> Fraction:
    return x if isinstance(x, Fraction) else Fraction(x, y)


def poly_zero(N: int) -> Poly:
    return [Fraction(0) for _ in range(N + 1)]


def poly_const(c: int | Fraction, N: int) -> Poly:
    out = poly_zero(N)
    out[0] = q(c)
    return out


def poly_var(N: int) -> Poly:
    out = poly_zero(N)
    if N >= 1:
        out[1] = Fraction(1)
    return out


def poly_add(a: Sequence[Fraction], b: Sequence[Fraction], N: int) -> Poly:
    out = poly_zero(N)
    for i in range(N + 1):
        out[i] = (a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
    return out


def poly_scale(a: Sequence[Fraction], c: int | Fraction, N: int) -> Poly:
    cc = q(c)
    return [cc * (a[i] if i < len(a) else 0) for i in range(N + 1)]


def poly_mul(a: Sequence[Fraction], b: Sequence[Fraction], N: int) -> Poly:
    out = poly_zero(N)
    for i, ai in enumerate(a):
        if i > N:
            break
        if ai == 0:
            continue
        upper = min(len(b) - 1, N - i)
        for j in range(upper + 1):
            bj = b[j]
            if bj:
                out[i + j] += ai * bj
    return out


def poly_inv(a: Sequence[Fraction], N: int) -> Poly:
    if not a or a[0] == 0:
        raise ZeroDivisionError("formal power series has zero constant term")
    out = poly_zero(N)
    out[0] = 1 / a[0]
    for n in range(1, N + 1):
        s = Fraction(0)
        for i in range(1, min(n, len(a) - 1) + 1):
            s += a[i] * out[n - i]
        out[n] = -s / a[0]
    return out


def poly_pow(a: Sequence[Fraction], exponent: int, N: int) -> Poly:
    if exponent < 0:
        return poly_pow(poly_inv(a, N), -exponent, N)
    result = poly_const(1, N)
    base = list(a[: N + 1]) + [Fraction(0)] * max(0, N + 1 - len(a))
    e = exponent
    while e:
        if e & 1:
            result = poly_mul(result, base, N)
        e >>= 1
        if e:
            base = poly_mul(base, base, N)
    return result


def poly_compose(f: Sequence[Fraction], g: Sequence[Fraction], N: int) -> Poly:
    """Return f(g), truncated, using Horner. Requires g(0)=0."""
    if g[0] != 0:
        raise ValueError("composition helper requires g(0)=0")
    out = poly_zero(N)
    max_i = min(N, len(f) - 1)
    for i in range(max_i, -1, -1):
        out = poly_mul(out, g, N)
        out[0] += f[i]
    return out


def fmt_fraction(x: Fraction) -> str:
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def is_power_of_two(n: int) -> bool:
    return n > 0 and (n & (n - 1)) == 0


def v2_int(n: int) -> int:
    if n == 0:
        raise ValueError("v2(0) is undefined")
    n = abs(n)
    return (n & -n).bit_length() - 1


def theta_direct(d: int) -> Poly:
    """Route 1: direct binomial convolution in mu."""
    validate_d(d)
    N = d - 2
    out = poly_zero(N)
    for a in range(d // 2 + 1):
        left = comb(d // 2, a)
        for b in range(N - a + 1):
            right = Fraction(((-1) ** b) * comb(d + b - 1, b), 2**b)
            out[a + b] += Fraction(2 ** (d - 4) * left) * right
    return out


def theta_stable_spinor(d: int) -> Poly:
    """Route 2: reconstruct from the two stable spinor identities."""
    validate_d(d)
    N = d - 2
    L = poly_add(poly_const(1, N), poly_var(N), N)        # 1+mu
    one_plus_L = poly_add(poly_const(1, N), L, N)         # 2+mu
    sigma_E = poly_scale(
        poly_mul(poly_pow(L, -(d // 2), N), poly_pow(one_plus_L, d, N), N),
        Fraction(1, 2),
        N,
    )
    # Sigma(E) Sigma(eta)=2^(2d-4), and S^+=Sigma(eta)/2.
    theta = poly_scale(poly_inv(sigma_E, N), 2 ** (2 * d - 5), N)
    return theta


def theta_chern_character(d: int) -> Poly:
    """Route 3: compute in h via ch, then substitute h=log(1+mu)."""
    validate_d(d)
    N = d - 2

    # cosh(h/2) = sum h^(2j)/(2^(2j)(2j)!).
    cosh_half = poly_zero(N)
    for degree in range(0, N + 1, 2):
        cosh_half[degree] = Fraction(1, (2**degree) * factorial(degree))
    ch_h = poly_scale(poly_pow(cosh_half, -d, N), 2 ** (d - 4), N)

    # h = log(1+mu).
    log_L = poly_zero(N)
    for k in range(1, N + 1):
        log_L[k] = Fraction(1 if k % 2 else -1, k)
    return poly_compose(ch_h, log_L, N)


def validate_d(d: int) -> None:
    if d < 4 or d % 2:
        raise ValueError("d must be even and at least 4")


def top_single_sum(d: int) -> Fraction:
    """Independent closed single sum for [mu^(d-2)] Theta_d."""
    validate_d(d)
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


def fractional_pair(d: int) -> Dict[str, object]:
    validate_d(d)
    n = d - 2
    A = comb(2 * n + 1, n)
    B = comb(2 * n, n - 1)
    pair = Fraction(A - d * B, 4)
    return {
        "d": d,
        "n": n,
        "A": str(A),
        "B": str(B),
        "v2_A": v2_int(A),
        "v2_B": v2_int(B),
        "v2_dB": v2_int(d * B),
        "pair": fmt_fraction(pair),
        "pair_denominator": pair.denominator,
        "pair_mod_Z": fmt_fraction(pair - (pair.numerator // pair.denominator)),
    }


def geometry_ledger(d: int) -> Dict[str, int]:
    validate_d(d)
    m = 4 * d - 6
    row = {
        "d": d,
        "m": m,
        "dim_M": 2 * d - 2,
        "dim_E0": m - 1,
        "rank_nu": (m - 1) - (2 * d - 2),
        "dim_H": 2 * d - 4,
        "rank_eta": 2 * d - 6,
        "dim_Pi": m - 2,
        "rank_xi": (m - 2) - (2 * d - 4),
        "rank_normal_H_in_M": 2,
        "half_spinor_rank": 2 ** (d - 4),
    }
    assert row["rank_nu"] == 2 * d - 5
    assert row["rank_eta"] == row["rank_nu"] - 1
    assert row["rank_xi"] == row["dim_H"]
    assert row["rank_xi"] == row["rank_normal_H_in_M"] + row["rank_eta"]
    return row


def coefficient_row(d: int, coeffs: Sequence[Fraction]) -> Dict[str, object]:
    nonintegral = [i for i, c in enumerate(coeffs) if c.denominator != 1]
    return {
        "d": d,
        "d_minus_2_power_of_two": is_power_of_two(d - 2),
        "half_spinor_rank": 2 ** (d - 4),
        "constant_coefficient": fmt_fraction(coeffs[0]),
        "all_coefficients_integral": not nonintegral,
        "nonintegral_indices": nonintegral,
        "top_coefficient": fmt_fraction(coeffs[-1]),
        "top_denominator": coeffs[-1].denominator,
    }


def verify(max_expand_d: int, max_power_s: int, max_ch_d: int) -> Dict[str, object]:
    if max_expand_d < 4:
        raise ValueError("max_expand_d must be at least 4")
    max_expand_d -= max_expand_d % 2

    direct_cache: Dict[int, Poly] = {}
    route12_checked: List[int] = []
    scan: List[Dict[str, object]] = []

    for d in range(4, max_expand_d + 1, 2):
        geometry_ledger(d)
        r1 = theta_direct(d)
        r2 = theta_stable_spinor(d)
        assert r1 == r2, f"route 1/2 mismatch at d={d}"
        assert r1[0] == 2 ** (d - 4), (d, r1[0])
        assert r1[-1] == top_single_sum(d), (d, r1[-1], top_single_sum(d))
        direct_cache[d] = r1
        route12_checked.append(d)

        nonintegral = any(c.denominator != 1 for c in r1)
        expected = is_power_of_two(d - 2)
        # This is an empirical scan through max_expand_d, not needed for theorem.
        assert nonintegral == expected, (d, nonintegral, expected)
        scan.append(coefficient_row(d, r1))

    ch_dims = set(range(4, min(max_ch_d, max_expand_d) + 1, 2))
    for s in range(1, max_power_s + 1):
        d = (1 << s) + 2
        if d <= max_expand_d:
            ch_dims.add(d)
    route3_checked: List[int] = []
    for d in sorted(ch_dims):
        r3 = theta_chern_character(d)
        assert r3 == direct_cache[d], f"route 3 mismatch at d={d}"
        route3_checked.append(d)

    power_rows: List[Dict[str, object]] = []
    for s in range(1, max_power_s + 1):
        n = 1 << s
        d = n + 2
        C = comb(2 * n, n)
        A = comb(2 * n + 1, n)
        B = comb(2 * n, n - 1)

        assert Fraction(2 * n + 1, n + 1) * C == A
        assert Fraction(n, n + 1) * C == B
        assert v2_int(C) == 1
        assert v2_int(A) == 1
        assert v2_int(d * B) >= 4
        assert v2_int(A - d * B) == 1

        pair = Fraction(A - d * B, 4)
        assert pair.denominator == 2

        expanded_top = None
        if d <= max_expand_d:
            top = direct_cache[d][-1]
            assert (top - pair).denominator == 1
            assert top.denominator == 2
            expanded_top = fmt_fraction(top)

        power_rows.append({
            "s": s,
            "d": d,
            "n": n,
            "v2_C": v2_int(C),
            "v2_A": v2_int(A),
            "v2_B": v2_int(B),
            "v2_dB": v2_int(d * B),
            "v2_A_minus_dB": v2_int(A - d * B),
            "fractional_pair_mod_Z": "1/2",
            "expanded_top_coefficient": expanded_top,
        })

    featured_dims = [d for d in [4, 6, 8, 10, 12, 14, 16, 18, 34, 66] if d <= max_expand_d]
    featured = [coefficient_row(d, direct_cache[d]) for d in featured_dims]

    return {
        "status": "EXACT-PASS",
        "arithmetic": "fractions.Fraction and integer arithmetic only",
        "max_expanded_even_dimension": max_expand_d,
        "max_power_s": max_power_s,
        "route_1_direct_mu_checked_dimensions": route12_checked,
        "route_2_stable_spinor_checked_dimensions": route12_checked,
        "route_3_chern_character_checked_dimensions": route3_checked,
        "geometry_ledger_examples": [geometry_ledger(d) for d in featured_dims],
        "power_sequence_checks": power_rows,
        "featured_dimensions": featured,
        "empirical_integrality_scan": scan,
        "scope_note": (
            "The empirical iff scan is not used in the theorem. "
            "The theorem uses only: d-2=2^s implies half-integral top coefficient."
        ),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-expand-d", type=int, default=128)
    parser.add_argument("--max-power-s", type=int, default=12)
    parser.add_argument("--max-ch-d", type=int, default=34)
    parser.add_argument("--json", type=Path, default=Path("spinor_exact_report.json"))
    args = parser.parse_args()

    report = verify(args.max_expand_d, args.max_power_s, args.max_ch_d)
    args.json.parent.mkdir(parents=True, exist_ok=True)
    args.json.write_text(json.dumps(report, indent=2), encoding="utf-8")

    print("EXACT-PASS")
    print("route 1 = direct mu-series")
    print("route 2 = stable-spinor K-theory inversion")
    print("route 3 = Chern character via cosh(h/2)^(-d)")
    print(
        "route 1/2 checked: every even d=4,...,"
        f"{report['max_expanded_even_dimension']}"
    )
    print(
        "route 3 checked dimensions:",
        ", ".join(map(str, report["route_3_chern_character_checked_dimensions"])),
    )
    print()
    print(" d   d-2 pow2?   integral K-coeffs?   top coefficient")
    for row in report["featured_dimensions"]:
        print(
            f"{row['d']:2d}   {str(row['d_minus_2_power_of_two']):>10s}   "
            f"{str(row['all_coefficients_integral']):>18s}   {row['top_coefficient']}"
        )
    print()
    for row in report["power_sequence_checks"][:6]:
        print(
            f"d={row['d']}: v2(A)={row['v2_A']}, "
            f"v2(dB)={row['v2_dB']}, v2(A-dB)={row['v2_A_minus_dB']}, "
            f"top={row['expanded_top_coefficient']}"
        )
    print("wrote", args.json)


if __name__ == "__main__":
    main()
