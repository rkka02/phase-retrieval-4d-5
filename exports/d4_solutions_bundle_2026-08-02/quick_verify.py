#!/usr/bin/env python3
"""자기완결 수치 검증기 — 이 번들만으로 실행 가능 (numpy/scipy만 필요).

용도: 프레임 A(4×11)가 위상복원 단사 후보인지 수치적으로 냄새 맡기.
  1) 리프트 커널 차원이 5인지 (11 = 4d−5 에서 기대값 s = d²−m = 5)
  2) 커널 안에서 rank≤2 헤르미트 행렬을 찾는 공격(lbfgs)이 실패하는지
     — 실패할수록(잔여 꼬리 에너지가 클수록) 좋은 후보.

이것은 증명이 아니다. 확정 판정은 certified/ 의 msolve·Macaulay2 인증서가
담당한다 (실수해 0을 유리수 연산으로 셈). 여기 공격이 주는 것은 μ₂의
**상한**뿐이다: 공격이 뚫으면 확실히 나쁜 프레임, 못 뚫으면 "아마 좋음".

사용:
  python3 quick_verify.py certified/frame_d4_m11_margin18026.json
  python3 quick_verify.py --npz winners_numerical.npz --index 0
"""

import argparse
import json

import numpy as np
from scipy.optimize import minimize


def hvec(Q):
    """헤르미트 4×4 → R^16 (Frobenius 등거리): 대각 4 + 비대각 √2·(re,im) 12."""
    d = Q.shape[0]
    out = [Q[i, i].real for i in range(d)]
    for i in range(d):
        for j in range(i + 1, d):
            out += [np.sqrt(2) * Q[i, j].real, np.sqrt(2) * Q[i, j].imag]
    return np.array(out)


def hvec_inv(v, d=4):
    Q = np.zeros((d, d), complex)
    k = d
    for i in range(d):
        Q[i, i] = v[i]
    for i in range(d):
        for j in range(i + 1, d):
            Q[i, j] = (v[k] + 1j * v[k + 1]) / np.sqrt(2)
            Q[j, i] = Q[i, j].conjugate()
            k += 2
    return Q


def kernel_basis(A):
    """L_A 의 커널 (행 = hvec(a_j a_j†)). 반환: (16×s 정규직교 기저, 특이값)."""
    m = A.shape[1]
    L = np.stack([hvec(np.outer(A[:, j], A[:, j].conj())) for j in range(m)])
    _u, s, vt = np.linalg.svd(L)
    tol = max(s.max() * max(L.shape) * np.finfo(float).eps * 10, 1e-10)
    K = vt[int(np.sum(s >= tol)):]
    return K.T, s


def tail_energy(K, t):
    Q = hvec_inv(K @ t)
    ev = np.linalg.eigvalsh(Q)
    idx = np.argsort(-np.abs(ev))
    tail = ev[idx[2:]]
    return float(np.sum(tail ** 2))


def attack(K, restarts=32, seed=0):
    rng = np.random.default_rng(seed)
    s = K.shape[1]
    best = np.inf
    for _ in range(restarts):
        t0 = rng.standard_normal(s)
        t0 /= np.linalg.norm(t0)
        r = minimize(lambda t: tail_energy(K, t / np.linalg.norm(t)), t0,
                     method="L-BFGS-B", options={"maxiter": 300})
        best = min(best, r.fun)
    return best


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("frame", nargs="?", help="frame JSON (A_re/A_im)")
    ap.add_argument("--npz", help="winners_numerical.npz")
    ap.add_argument("--index", type=int, default=0)
    ap.add_argument("--restarts", type=int, default=32)
    args = ap.parse_args()

    if args.npz:
        z = np.load(args.npz, allow_pickle=False)
        A = z["A_re"][args.index] + 1j * z["A_im"][args.index]
        name = f"{z['run'][args.index]} #{z['config_id'][args.index]}"
    else:
        js = json.load(open(args.frame))
        A = np.array(js["A_re"], float) + 1j * np.array(js["A_im"], float)
        name = js.get("name", args.frame)
    A = A / np.linalg.norm(A, axis=0, keepdims=True)

    K, svals = kernel_basis(A)
    s = K.shape[1]
    print(f"[{name}]")
    print(f"커널 차원 s = {s} (기대 5)  ·  L_A 최소 특이값 = {svals.min():.2e}")
    if s != 5:
        print("→ 퇴화 프레임 (기대 커널 차원 아님)")
        return
    best = attack(K, restarts=args.restarts)
    print(f"rank≤2 공격 최소 꼬리 에너지 (재시작 {args.restarts}) = {best:.3e}")
    print("→ " + ("공격 실패 = 단사 후보 (수치적)" if best > 1e-8
                 else "공격 성공 = 충돌 존재, 후보 탈락"))


if __name__ == "__main__":
    main()
