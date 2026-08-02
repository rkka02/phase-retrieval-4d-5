"""two-line 4d−5 일반화 프로그램 (2026-08-02, 003 검증 직후 착수).

정리 틀 (003의 d=6 증명에서 차원-일반 부분은 그대로):
  a(z) = (1, z̄, …, z̄^{d−1})ᵀ, 실선 2d−1점 + 회전선 ζ·s (2d−4점, s 0 아님,
  |ζ|=1 유리, ζ² 무한 위수) ⇒ 모든 비자명 모호성은 y = conj(x) 켤레 반전이고,
  그것은 Gr(2,d) 단일 차트(p₁₂=1) 위 정방 시스템의 실점.
  ∴ 그 시스템에 실해가 없으면 프레임은 위상복원 가능 — m = 4d−5.

d마다 남는 일 = 이 시스템의 exact 실근 부재 인증 (기대 복소 차수 =
deg Gr(2,d) = Catalan(d−2): d=4→2, 6→14, 7→42, 8→132).

시스템 구성 (차트 u=(1,0,α₃..α_d), v=(0,1,β₃..β_d)):
  D(t) = |p_x(ζt)|² − |p_x̄(ζt)|² = −4 Σ_{n≥1} dₙ tⁿ,
  dₙ = Σ_{p<q, p+q=n+2} sin((q−p)φ)·p_pq,  p_pq = u_p v_q − u_q v_p.
  회전선 2d−4점에서 D=0 ⇔ Σ dₙ tⁿ = c·t·g(t), g = Π(t−s_ℓ).
  d₁ = sinφ (차트) ⇒ c = sinφ/g₀ ⇒ 방정식: g₀·dₙ − g_{n−1}·sinφ = 0,
  n = 2..2d−3  (2d−4개, 변수 2(d−2)개 — 정방).

실근 판정은 msolve(유리수 exact, RUR+실근 격리)로 — 프로젝트가 이미
신뢰 기반으로 쓰는 엔진. sympy Gröbner는 작은 d의 교차확인용.

사용:
  python3 code/verifier/twoline_general.py --d 6                 # 003 재현
  python3 code/verifier/twoline_general.py --d 7 --search 200    # 새 정리 탐색
"""

from __future__ import annotations

import argparse
import itertools
import json
import subprocess
import sys
import time
from fractions import Fraction
from pathlib import Path

import numpy as np
import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from verifier.run_msolve_kernel import interpret_msolve  # noqa: E402

# |ζ|=1 유리 위상 후보 (피타고라스): cosφ = a/c, 0·±1·±1/2 아님 → 무한 위수 (Niven)
ZETAS = {
    "24/25": (Fraction(-7, 25), Fraction(24, 25)),
    "4/5": (Fraction(3, 5), Fraction(4, 5)),
    "12/13": (Fraction(5, 13), Fraction(12, 13)),
    "15/17": (Fraction(8, 17), Fraction(15, 17)),
    "21/29": (Fraction(20, 29), Fraction(21, 29)),
}


def sin_multiples(cos_phi: Fraction, sin_phi: Fraction, kmax: int) -> list[sp.Rational]:
    """sin(kφ), k=1..kmax — ζ^k 의 허수부 (exact)."""
    zeta = sp.Rational(cos_phi) + sp.I * sp.Rational(sin_phi)
    out, power = [], sp.Integer(1)
    for _ in range(kmax):
        power = sp.expand(power * zeta)
        out.append(sp.Rational(sp.im(power)))
    return out


def build_system(d: int, cos_phi: Fraction, sin_phi: Fraction,
                 s_points: tuple[int, ...]):
    """차트 정방 시스템 (변수, 정수계수 다항식 리스트) 반환."""
    assert len(s_points) == 2 * d - 4 and all(s != 0 for s in s_points)
    assert len(set(s_points)) == len(s_points)
    nvar = d - 2
    alphas = sp.symbols(f"a3:{d + 1}")   # a3..ad
    betas = sp.symbols(f"b3:{d + 1}")
    t = sp.Symbol("t")
    g_poly = sp.Poly(sp.prod(t - s for s in s_points), t, domain=sp.QQ)
    g = [sp.Rational(g_poly.nth(k)) for k in range(2 * d - 3)]
    sins = sin_multiples(cos_phi, sin_phi, d - 1)

    def u_of(i):  # 1-indexed
        if i == 1:
            return sp.Integer(1)
        if i == 2:
            return sp.Integer(0)
        return alphas[i - 3]

    def v_of(i):
        if i == 1:
            return sp.Integer(0)
        if i == 2:
            return sp.Integer(1)
        return betas[i - 3]

    def plucker(p, q):
        return sp.expand(u_of(p) * v_of(q) - u_of(q) * v_of(p))

    eqs = []
    for n in range(2, 2 * d - 2):        # n = 2..2d−3
        dn = sp.Integer(0)
        for p in range(1, d + 1):
            q = n + 2 - p
            if p < q <= d:
                dn += sins[q - p - 1] * plucker(p, q)
        expr = sp.together(g[0] * dn - g[n - 1] * sins[0])
        num = sp.expand(expr.as_numer_denom()[0])
        poly = sp.Poly(num, *alphas, *betas, domain=sp.QQ)
        _, prim = poly.primitive()
        eqs.append(prim)
    return (alphas, betas), eqs


def msolve_realcount(varnames: list[str], eqs, workdir: Path,
                     tag: str, timeout: int = 900) -> dict:
    ms_in = workdir / f"twoline_{tag}.ms"
    with open(ms_in, "w") as f:
        f.write(",".join(varnames) + "\n0\n")
        f.write(",\n".join(
            sp.sstr(e.as_expr()).replace("**", "^") for e in eqs) + "\n")
    ms_out = workdir / f"twoline_{tag}.msout"
    t0 = time.time()
    r = subprocess.run(["msolve", "-f", str(ms_in), "-o", str(ms_out)],
                       capture_output=True, text=True, timeout=timeout)
    wall = time.time() - t0
    info = interpret_msolve(ms_out.read_text(), len(varnames))
    return {**info, "wall_s": wall, "exit": r.returncode}


def frame_of(d: int, cos_phi: Fraction, sin_phi: Fraction,
             s_points: tuple[int, ...]) -> np.ndarray:
    """수치 프레임 (열 정규화) — 냄새 테스트용."""
    zeta = complex(cos_phi) + 1j * complex(sin_phi)
    rpts = [complex(r) for r in range(-(d - 1), d)]
    cols = [np.array([np.conj(z) ** k for k in range(d)]) for z in rpts]
    cols += [np.array([np.conj(zeta * s) ** k for k in range(d)]) for s in s_points]
    A = np.stack(cols, axis=1)
    return A / np.linalg.norm(A, axis=0, keepdims=True)


def _numeric_kernel_data(A: np.ndarray) -> dict:
    """ker L_A 차원의 수치 추정 — 원 레포 miner/geometry.kernel_data의 축소 자체구현.

    hvec 좌표(CONVENTION §9.2)의 lifted 행렬 특이값으로 rank를 센다.
    """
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
    sv = np.linalg.svd(M, compute_uv=False)
    tol = max(M.shape) * np.finfo(float).eps * sv[0]
    rank = int((sv > tol).sum())
    return {"s": d * d - rank,
            "sigma_min_used": float(sv[rank - 1]) if rank else 0.0,
            "tol": float(tol)}


def check_candidate(d: int, zeta_name: str, s_points: tuple[int, ...],
                    workdir: Path, *, numeric: bool = True,
                    timeout: int = 900) -> dict:
    cos_phi, sin_phi = ZETAS[zeta_name]
    (alphas, betas), eqs = build_system(d, cos_phi, sin_phi, s_points)
    varnames = [str(v) for v in alphas] + [str(v) for v in betas]
    res = msolve_realcount(varnames, eqs, workdir,
                           f"d{d}_{zeta_name.replace('/', '_')}_"
                           + "_".join(str(s).replace('-', 'm') for s in s_points),
                           timeout=timeout)
    out = {"d": d, "m": 4 * d - 5, "zeta": zeta_name, "s": list(s_points),
           "dim_flag": res["dim_flag"], "n_real": res["n_real"],
           "msolve_wall_s": round(res["wall_s"], 2),
           "n_eqs": len(eqs), "n_vars": len(varnames)}
    out["certified"] = (res["dim_flag"] == 0 and res["n_real"] == 0)
    if out["certified"] and numeric:
        # 냄새 테스트: 커널 차원 (d²−m 기대) — 번들판은 numpy 자체구현 사용
        A = frame_of(d, cos_phi, sin_phi, s_points)
        kd = _numeric_kernel_data(A)
        out["kernel_s"] = kd["s"]
        out["kernel_expected"] = d * d - (4 * d - 5)
        out["sigma_min"] = float(kd["sigma_min_used"])
    return out


def search(d: int, workdir: Path, budget: int = 100,
           smax: int | None = None) -> list[dict]:
    """(ζ, s) 후보 순회 — certified 발견 시 즉시 반환 (계속 원하면 budget↑)."""
    smax = smax or (d - 1)
    pool = [x for x in range(-smax, smax + 1) if x != 0]
    need = 2 * d - 4
    tried = 0
    results = []
    for zeta_name in ZETAS:
        for s_points in itertools.combinations(pool, need):
            tried += 1
            if tried > budget:
                return results
            r = check_candidate(d, zeta_name, s_points, workdir, numeric=False)
            results.append(r)
            print(f"[{tried}] d={d} ζ={zeta_name} s={s_points} → "
                  f"dim={r['dim_flag']} 실해 {r['n_real']} "
                  f"({r['msolve_wall_s']}s){'  ★ CERTIFIED' if r['certified'] else ''}",
                  flush=True)
            if r["certified"]:
                return results
    return results


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, required=True)
    ap.add_argument("--zeta", default="24/25")
    ap.add_argument("--s", default=None, help="쉼표 구분 (기본: 003 스타일)")
    ap.add_argument("--search", type=int, default=0, help="탐색 예산 (후보 수)")
    ap.add_argument("--timeout", type=int, default=900)
    args = ap.parse_args()
    workdir = Path("out")
    workdir.mkdir(exist_ok=True)

    if args.search:
        results = search(args.d, workdir, budget=args.search)
        wins = [r for r in results if r["certified"]]
        print(f"\n탐색 종료: {len(results)}개 시도, certified {len(wins)}개")
        if wins:
            print(json.dumps(wins[0], indent=1))
        return

    if args.s:
        s_points = tuple(int(x) for x in args.s.split(","))
    else:
        # 003 스타일 기본: 0을 제외한 저높이 정수를 앞에서부터 2d−4개
        need = 2 * args.d - 4
        pool = [x for x in range(-(args.d - 1), args.d) if x != 0]
        s_points = tuple(pool[:need])
    r = check_candidate(args.d, args.zeta, s_points, workdir,
                        timeout=args.timeout)
    print(json.dumps(r, indent=1))


if __name__ == "__main__":
    main()
