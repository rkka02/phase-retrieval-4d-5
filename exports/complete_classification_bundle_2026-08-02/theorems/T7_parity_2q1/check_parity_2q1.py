#!/usr/bin/env python3
"""PARITY_2Q1_LOWER_BOUND.md의 수치 검산 (exact 정수 산술).

1. Δ_d 공식 vs 프로젝트 기지 상수 D_4, D_6, D_7, D_8
2. 인수분해 Δ_d = C(2d−3, d−1)·Catalan(d−2)
3. ν₂(Δ_d) = 2(s₂(d−1)−1)  (직접 계산 대조, d ≤ 60)
4. Δ_d 홀수 ⟺ d−1 = 2^q;  Δ₉ = 2,760,615
"""
import json
from math import comb, factorial


def delta(d):
    return factorial(2 * d - 3) * factorial(2 * d - 4) // (
        factorial(d - 1) ** 2 * factorial(d - 2) ** 2
    )


def catalan(n):
    return comb(2 * n, n) // (n + 1)


def nu2(n):
    v = 0
    while n % 2 == 0:
        n //= 2
        v += 1
    return v


def s2(n):
    return bin(n).count("1")


KNOWN = {4: 20, 6: 1764, 7: 19404, 8: 226512}

report = {"known_constants": {}, "factorization_ok": True, "nu2_ok": True, "odd_iff_pow2_ok": True}

for d, D in KNOWN.items():
    ok = delta(d) == D
    report["known_constants"][d] = {"formula": delta(d), "project": D, "match": ok}
    assert ok, (d, delta(d), D)

for d in range(4, 61):
    dd = delta(d)
    assert dd == comb(2 * d - 3, d - 1) * catalan(d - 2), d
    assert nu2(dd) == 2 * (s2(d - 1) - 1), d
    assert (dd % 2 == 1) == ((d - 1) & (d - 2) == 0), d

report["delta_9"] = delta(9)
assert delta(9) == 2760615 and delta(9) % 2 == 1
report["odd_dimensions_leq_100"] = [d for d in range(4, 101) if delta(d) % 2 == 1]

print(json.dumps(report, indent=2))
print("ALL_PARITY_CHECKS_PASSED")
