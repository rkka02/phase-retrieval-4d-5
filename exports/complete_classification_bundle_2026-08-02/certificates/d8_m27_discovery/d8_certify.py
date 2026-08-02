#!/usr/bin/env python3
"""d=8 실해-0 발견 3건의 검증 심화: sympy 독립 교차 + 강건성 + g(Q) 수치 대조."""
import json
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from itertools import combinations
from pathlib import Path

import numpy as np

sys.path.insert(0, "/Users/mw/Desktop/phase-retrieval-d6")
from verifier import twoline_fast as tf          # noqa: E402
from verifier import twoline_general as tg       # noqa: E402

NEW = {
    "40/41neg": (Fraction(-9, 41), Fraction(40, 41)),
    "84/85neg": (Fraction(-13, 85), Fraction(84, 85)),
    "99/101neg": (Fraction(-20, 101), Fraction(99, 101)),
    "60/61neg": (Fraction(-11, 61), Fraction(60, 61)),
    # 각 창(|cosφ| 0.08~0.30) 지도용 추가 피타고라스
    "144/145neg": (Fraction(-17, 145), Fraction(144, 145)),
    "180/181neg": (Fraction(-19, 181), Fraction(180, 181)),
    "264/265neg": (Fraction(-23, 265), Fraction(264, 265)),
    "312/313neg": (Fraction(-25, 313), Fraction(312, 313)),
    "255/257neg": (Fraction(-32, 257), Fraction(255, 257)),
    "323/325neg": (Fraction(-36, 325), Fraction(323, 325)),
    "195/197neg": (Fraction(-28, 197), Fraction(195, 197)),
    "260/269neg": (Fraction(-69, 269), Fraction(260, 269)),
}
for n, (c, s) in NEW.items():
    assert c * c + s * s == 1, n
tf.ZETAS.update(NEW)
tg.ZETAS.update(NEW)

S004 = tuple(int(x) for x in (-7, -6, -5, -4, -3, -2, -1, 1, 3, 4, 6, 7))
WINNERS = ["84/85neg", "99/101neg", "60/61neg"]
WD = Path(__file__).parent / "d8_ms"
WD.mkdir(exist_ok=True)
OUT = {}

# ── [C] sympy 독립 경로 교차검증 (시스템을 다른 코드로 재구축) + 커널 냄새 ──
print("[C] sympy 독립 교차검증", flush=True)
cross = {}
for z in WINNERS:
    r = tg.check_candidate(8, z, S004, WD, numeric=True)
    cross[z] = r
    print(f"  ζ={z}: dim={r['dim_flag']} 실해 {r['n_real']} certified={r['certified']} "
          f"kernel {r.get('kernel_s')}/{r.get('kernel_expected')} σ_min {r.get('sigma_min', 0):.2e}",
          flush=True)
OUT["cross_check_sympy"] = cross

# ── [D] 강건성: 양수구멍 21조합 × 승자 3각 + 각 창 지도 8각 × S004 ──
print("[D] 강건성·각 창 스윕", flush=True)
pos_all = [1, 2, 3, 4, 5, 6, 7]
holes = [tuple(sorted([-7, -6, -5, -4, -3, -2, -1] + list(c)))
         for c in combinations(pos_all, 5)]
jobs = [(z, h) for z in WINNERS for h in holes]
jobs += [(z, S004) for z in NEW if z not in WINNERS and z != "40/41neg"]
rob = []
with ThreadPoolExecutor(max_workers=6) as ex:
    futs = {ex.submit(tf.real_count, 8, z, [Fraction(x) for x in s], WD,
                      f"rob_{z.replace('/', '_')}_{abs(hash(s)) % 10**8}"): (z, s)
            for z, s in jobs}
    for f in futs:
        z, s = futs[f]
        r = f.result()
        rob.append({"zeta": z, "s_pos": [x for x in s if x > 0],
                    "dim": r["dim_flag"], "n_real": r["n_real"]})
zeros = [r for r in rob if r["dim"] == 0 and r["n_real"] == 0]
print(f"  총 {len(rob)}평가, 실해 0: {len(zeros)}개", flush=True)
by_zeta = {}
for r in rob:
    if r["dim"] == 0 and r["n_real"] == 0:
        by_zeta.setdefault(r["zeta"], []).append(r["s_pos"])
for z, ss in sorted(by_zeta.items()):
    print(f"  ζ={z}: 실해0 {len(ss)}개 — 양수부 {ss[:6]}{'...' if len(ss) > 6 else ''}", flush=True)
OUT["robustness"] = {"total": len(rob), "zeros": zeros}

# ── [E] g(Q)=||∧³Q||² 수치 검출기: 004후보(실해2) vs 승자(실해0) 대조 ──
print("[E] g(Q) 수치 검출기 대조", flush=True)


def kernel_basis(A):
    d, m = A.shape
    rows = []
    for j in range(m):
        P = np.outer(A[:, j], A[:, j].conj())
        row = [P[i, i].real for i in range(d)]
        for i in range(d):
            for k in range(i + 1, d):
                row += [np.sqrt(2) * P[i, k].real, np.sqrt(2) * P[i, k].imag]
        rows.append(row)
    M = np.array(rows)
    U, sv, Vt = np.linalg.svd(M)
    tol = max(M.shape) * np.finfo(float).eps * sv[0]
    rank = int((sv > tol).sum())
    V = Vt[rank:]                      # (s, d²) hvec 좌표의 커널 기저
    # hvec → Hermitian 행렬
    Bs = []
    for v in V:
        Q = np.zeros((d, d), complex)
        idx = 0
        for i in range(d):
            Q[i, i] = v[idx]; idx += 1
            for k in range(i + 1, d):
                Q[i, k] += v[idx] / np.sqrt(2); Q[k, i] += v[idx] / np.sqrt(2); idx += 1
                Q[i, k] += 1j * v[idx] / np.sqrt(2); Q[k, i] += -1j * v[idx] / np.sqrt(2); idx += 1
        Bs.append(Q)
    return M.shape, rank, np.array(Bs)


def g_of(Q):
    lam = np.linalg.eigvalsh(Q)
    lam2 = lam * lam
    e1, e2, e3 = lam2.sum(), 0.0, 0.0
    # e3(λ²) = Σ_{i<j<k} λi²λj²λk² — 뉴턴 항등식 대신 직접
    from itertools import combinations as comb
    return float(sum(lam2[i] * lam2[j] * lam2[k] for i, j, k in comb(range(len(lam)), 3)))


def g_min(A, restarts=24, iters=400, seed=1):
    shape, rank, Bs = kernel_basis(A)
    s = len(Bs)
    rng = np.random.default_rng(seed)
    best = np.inf
    for _ in range(restarts):
        t = rng.standard_normal(s)
        t /= np.linalg.norm(t)
        lr = 0.3
        for it in range(iters):
            Q = np.tensordot(t, Bs, axes=1)
            Q /= np.linalg.norm(Q)
            # 수치 기울기 (유한차분은 느림 — 고유분해 기반 근사 대신 랜덤 좌표 하강)
            g0 = g_of(Q)
            if g0 < best:
                best = g0
            # 좌표 몇 개 흔들어 개선점 채택 (단순·견고)
            for _ in range(6):
                t2 = t + lr * rng.standard_normal(s)
                t2 /= np.linalg.norm(t2)
                Q2 = np.tensordot(t2, Bs, axes=1)
                Q2 /= np.linalg.norm(Q2)
                g2 = g_of(Q2)
                if g2 < g0:
                    t, g0 = t2, g2
                    if g2 < best:
                        best = g2
            lr *= 0.985
    return shape, rank, best


for tag, z in [("004후보(실해2)", "40/41neg"), ("기함후보(실해0)", "60/61neg")]:
    c, sph = tf.ZETAS[z] if z in tf.ZETAS else NEW[z]
    A = tg.frame_of(8, c, sph, S004)
    shape, rank, g = g_min(A)
    print(f"  {tag} ζ={z}: lifted {shape} rank={rank} (기대 27) → g_min ≈ {g:.3e}", flush=True)
    OUT.setdefault("g_detector", {})[z] = {"rank": rank, "g_min": g}

OUT["elapsed"] = time.strftime("%H:%M:%S")
Path(__file__).with_name("d8_certify_CDE.json").write_text(json.dumps(OUT, indent=1, default=str))
print("완료 → d8_certify_CDE.json", flush=True)
