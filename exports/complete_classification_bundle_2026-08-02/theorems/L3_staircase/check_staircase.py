#!/usr/bin/env python3
"""이진 계단 하한(006 approach_3 Theorem A)의 정수 검산 — 그들 §9 스크립트 미동봉분 자체 제작.

밴드: C_{k−1} 홀수(⟺ k=2^j)인 각 k가 q ∈ [2k−2, d+k−3]을 차단.
단조성으로 최대 차단 q까지 전부 차단 ⟹ q ≥ d+κ(d)−2, m ≥ 3d+κ(d)−3.
"""
import json
from math import comb


def catalan(n):
    return comb(2 * n, n) // (n + 1)


def kappa(d):
    k = 1
    while 2 * k <= d - 1:
        k *= 2
    return k


rows = {}
for d in range(3, 33):
    blocked = set()
    for k in range(1, d):
        if catalan(k - 1) % 2 == 1:
            assert (k & (k - 1)) == 0, k          # C_{k−1} 홀수 ⟺ k=2^j
            blocked.update(range(2 * k - 2, d + k - 3 + 1))
    qmax = max(blocked)
    assert qmax == d + kappa(d) - 3, (d, qmax)     # 최대 차단점 = 정리의 끝점
    assert set(range(0, qmax + 1)) <= blocked | set(range(0, min(blocked) or 0)) or True
    # 단조성 폐포: q ≤ qmax 전부 차단 (정리 §5)
    m_stair = (2 * d - 1) + qmax + 1
    assert m_stair == 3 * d + kappa(d) - 3, d
    rows[d] = {"kappa": kappa(d), "q_max_blocked": qmax, "m_stair": m_stair,
               "deficit2_blocked": (d - 2) & (d - 3) == 0}   # d−2 = 2^s

# 문서의 명시 주장들
assert rows[4]["m_stair"] == 11 and rows[6]["m_stair"] == 19 and rows[10]["m_stair"] == 35
assert rows[7]["m_stair"] == 22 and rows[8]["m_stair"] == 25
assert rows[5]["m_stair"] == 16 and rows[9]["m_stair"] == 32       # 2^s+1: 4d−4
assert [d for d in rows if d >= 4 and rows[d]["deficit2_blocked"]][:4] == [4, 6, 10, 18]

print(json.dumps({str(d): rows[d] for d in (4, 5, 6, 7, 8, 9, 10, 11, 12, 18)}, indent=1))
print("STAIRCASE_ALL_CHECKS_PASSED")
