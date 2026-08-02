#!/usr/bin/env python3
"""두-행 직사각형 Specht character 컴파일러 (005 approach_4 §6 제안 도구).

χ^{(n,n)}(μ) = [x^n]P_μ − [x^{n−1}]P_μ,  P_μ(x) = Π_j (1 + x^{μ_j}),  μ ⊢ 2n.

Levinson–Purbhoo: split pattern의 half-turn lower-problem signed real degree 후보.
χ=0인 μ가 실점-소멸 가능 아키텍처. 자기검증: χ^{(n,n)}(1^{2n}) = C_n (차원),
approach_4 계산 4건 재현.
"""
import json
from math import comb
from itertools import count


def chi_nn(n, mu):
    assert sum(mu) == 2 * n
    coef = [1] + [0] * (2 * n)
    for part in mu:
        new = coef[:]
        for i in range(2 * n - part + 1):
            if coef[i]:
                new[i + part] += coef[i]
        coef = new
    return coef[n] - coef[n - 1]


def partitions(total, maxpart=None):
    maxpart = maxpart or total
    if total == 0:
        yield ()
        return
    for first in range(min(total, maxpart), 0, -1):
        for rest in partitions(total - first, first):
            yield (first,) + rest


def catalan(n):
    return comb(2 * n, n) // (n + 1)


# ── 자기검증 ──────────────────────────────────────────────
for n in range(1, 11):
    assert chi_nn(n, (1,) * (2 * n)) == catalan(n), n          # 항등원 = 차원 = C_n

A4_VALUES = [  # approach_4 handoff의 계산 4건
    (2, (2, 1, 1), 0),        # d=7  결함-1        → 0 (T4 개통과 정합)
    (4, (2, 1, 1, 1, 1, 1, 1), 4),   # d=11 결함-1  → 4 (배터리 예측: 실해 ≥4)
    (4, (2, 2, 2, 1, 1), 0),  # d=11 결함-3형      → 0
    (5, (3, 1, 1, 1, 1, 1, 1, 1), 0),  # d=13 ternary → 0
]
for n, mu, want in A4_VALUES:
    got = chi_nn(n, mu)
    assert got == want, (n, mu, got, want)

# ── character-zero 후보 열거 ─────────────────────────────
report = {"self_checks": "PASSED (identity=Catalan n<=10, approach_4 4건 재현)"}
for d in (11, 13, 15, 19, 21):
    e = (d + 1) // 2
    n = e - 2
    zeros = []
    for mu in partitions(2 * n):
        if chi_nn(n, mu) == 0:
            cost = (len([p for p in mu if p > 1]), sum(p - 1 for p in mu))  # 블록수, 총결합도
            zeros.append({"mu": list(mu), "cost": cost})
    zeros.sort(key=lambda r: (r["cost"], len(r["mu"])))
    report[f"d={d} (n={n})"] = {
        "n_partitions": sum(1 for _ in partitions(2 * n)),
        "n_character_zero": len(zeros),
        "cheapest_zero_patterns": [r["mu"] for r in zeros[:6]],
    }

print(json.dumps(report, indent=2, ensure_ascii=False))
print("CHARACTER_COMPILER_ALL_CHECKS_PASSED")
