"""two-line 인증서 고속 탐색기 — n_real을 적합도로 (ζ, s) 공간을 하강.

sympy 없이 Fraction 산술로 .ms를 직접 방출 (~ms/후보), msolve 병렬 배치.
s는 유리수 허용 (분모 den 격자). 전략: 무작위 비대칭 샘플 + 최고점 국소 하강.

배경 (2026-08-02 심야): d=6·4는 즉시 인증(실해 0 존재), d=5는 패리티 벽(차수
Catalan(3)=5 홀수 ⇒ 실해 ≥1 항상), d=7·8은 저높이 정수 s에서 바닥 16·14 관찰 —
진짜 하한(실 계수 기하의 E–G류 불변량?)인지 탐색 부족인지 판별이 목적.
"""

from __future__ import annotations

import argparse
import itertools
import json
import random
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from verifier.run_msolve_kernel import interpret_msolve  # noqa: E402

ZETAS = {
    "24/25": (Fraction(-7, 25), Fraction(24, 25)),
    "4/5": (Fraction(3, 5), Fraction(4, 5)),
    "12/13": (Fraction(5, 13), Fraction(12, 13)),
    "15/17": (Fraction(8, 17), Fraction(15, 17)),
    "21/29": (Fraction(20, 29), Fraction(21, 29)),
    "7/25": (Fraction(24, 25), Fraction(7, 25)),      # 소각
    "20/101": (Fraction(99, 101), Fraction(20, 101)),  # 초소각
    "3/5neg": (Fraction(-4, 5), Fraction(3, 5)),
    # cos<0 소각 창 (2026-08-02 d=8 발견 지대): |cosφ| ≲ 0.25에서 d=8 실해 0 밀집
    "40/41neg": (Fraction(-9, 41), Fraction(40, 41)),      # 004 후보 각 — d=8 실해 2 (기각 대조)
    "84/85neg": (Fraction(-13, 85), Fraction(84, 85)),     # d=8 기함: 양수구멍 21조합 전부 실해 0
    "99/101neg": (Fraction(-20, 101), Fraction(99, 101)),
    "60/61neg": (Fraction(-11, 61), Fraction(60, 61)),
    "144/145neg": (Fraction(-17, 145), Fraction(144, 145)),
    "180/181neg": (Fraction(-19, 181), Fraction(180, 181)),
    "195/197neg": (Fraction(-28, 197), Fraction(195, 197)),
    "255/257neg": (Fraction(-32, 257), Fraction(255, 257)),
    "264/265neg": (Fraction(-23, 265), Fraction(264, 265)),
    "312/313neg": (Fraction(-25, 313), Fraction(312, 313)),
    "323/325neg": (Fraction(-36, 325), Fraction(323, 325)),
}


def sin_multiples(cos_phi: Fraction, sin_phi: Fraction, kmax: int) -> list[Fraction]:
    re, im = Fraction(1), Fraction(0)
    out = []
    for _ in range(kmax):
        re, im = re * cos_phi - im * sin_phi, re * sin_phi + im * cos_phi
        out.append(im)
    return out


def poly_from_roots(roots: list[Fraction]) -> list[Fraction]:
    """Π(t−s) 계수, 오름차순."""
    co = [Fraction(1)]
    for r in roots:
        co = [Fraction(0)] + co
        co = [co[k] - r * (co[k + 1] if k + 1 < len(co) else 0)
              for k in range(len(co) - 1)] + [co[-1]]
        # 위 접기가 헷갈리면 직접: new[k] = old[k-1] − r·old[k]
    return co


def poly_from_roots_safe(roots: list[Fraction]) -> list[Fraction]:
    co = [Fraction(1)]
    for r in roots:
        new = [Fraction(0)] * (len(co) + 1)
        for k, c in enumerate(co):
            new[k + 1] += c
            new[k] -= r * c
        co = new
    return co


def emit_system(d: int, zeta: str, s_points: list[Fraction]) -> tuple[list[str], str]:
    """변수명 리스트와 msolve 입력 본문(방정식 부분)을 만든다."""
    cos_phi, sin_phi = ZETAS[zeta]
    sins = sin_multiples(cos_phi, sin_phi, d - 1)
    g = poly_from_roots_safe(list(s_points))          # 차수 2d−4, g[k]=계수
    assert len(g) == 2 * d - 3
    names_a = [f"a{i}" for i in range(3, d + 1)]
    names_b = [f"b{i}" for i in range(3, d + 1)]
    lines = []
    for n in range(2, 2 * d - 2):
        # E_n = g0·d_n − g_{n−1}·sin1;  d_n = Σ_{p+q=n+2} sin_{q−p}·P_pq
        terms: dict[str, Fraction] = {}

        def add(mon: str, c: Fraction):
            if c:
                terms[mon] = terms.get(mon, Fraction(0)) + c

        for p in range(1, d + 1):
            q = n + 2 - p
            if not (p < q <= d):
                continue
            c = g[0] * sins[q - p - 1]
            if p == 1:
                add(f"b{q}", c)            # P_1q = b_q
            elif p == 2:
                add(f"a{q}", -c)           # P_2q = −a_q
            else:
                add(f"a{p}*b{q}", c)       # P_pq = a_p b_q − a_q b_p
                add(f"a{q}*b{p}", -c)
        add("1", -g[n - 1] * sins[0])
        # 분모 소거
        from math import lcm
        den = 1
        for c in terms.values():
            den = lcm(den, c.denominator)
        parts = []
        for mon, c in sorted(terms.items()):
            ci = c * den
            assert ci.denominator == 1
            v = int(ci)
            if v == 0:
                continue
            parts.append(f"{'+' if v > 0 and parts else ''}{v}"
                         + ("" if mon == "1" else f"*{mon}"))
        lines.append("".join(parts) if parts else "0")
    return names_a + names_b, ",\n".join(lines)


def real_count(d: int, zeta: str, s_points: list[Fraction], workdir: Path,
               tag: str, timeout: int = 300) -> dict:
    varnames, body = emit_system(d, zeta, s_points)
    ms_in = workdir / f"tl_{tag}.ms"
    ms_in.write_text(",".join(varnames) + "\n0\n" + body + "\n")
    ms_out = workdir / f"tl_{tag}.msout"
    t0 = time.time()
    try:
        subprocess.run(["msolve", "-f", str(ms_in), "-o", str(ms_out)],
                       capture_output=True, text=True, timeout=timeout)
        info = interpret_msolve(ms_out.read_text(), len(varnames))
    except subprocess.TimeoutExpired:
        info = {"dim_flag": -9, "n_real": 10 ** 6}
    return {**info, "wall_s": time.time() - t0}


def fitness(r: dict) -> int:
    if r["dim_flag"] != 0:
        return 10 ** 6      # 양차원/실패는 최악 취급
    return r["n_real"]


def search(d: int, *, budget: int, den: int, smax: int, seed: int,
           workers: int, workdir: Path, log_every: int = 25) -> dict:
    rng = random.Random(seed)
    need = 2 * d - 4
    grid = [Fraction(k, den) for k in range(-smax * den, smax * den + 1) if k != 0]
    zeta_names = list(ZETAS)

    def rand_cand():
        z = rng.choice(zeta_names)
        s = rng.sample(grid, need)
        return (z, tuple(sorted(s)))

    def neighbors(z, s, k=6):
        out = []
        for _ in range(k):
            s2 = list(s)
            i = rng.randrange(len(s2))
            step = Fraction(rng.choice([-2, -1, 1, 2]), den)
            cand = s2[i] + step
            if cand != 0 and cand not in s2 and abs(cand) <= smax:
                s2[i] = cand
                out.append((z, tuple(sorted(s2))))
        # ζ 이웃도 하나
        out.append((rng.choice(zeta_names), s))
        return out

    seen = set()
    best = None
    frontier: list[tuple[str, tuple]] = []
    n_eval = 0
    t0 = time.time()
    ex = ThreadPoolExecutor(max_workers=workers)

    def evaluate(cands):
        nonlocal n_eval, best
        cands = [c for c in cands if c not in seen]
        for c in cands:
            seen.add(c)
        futs = {ex.submit(real_count, d, z, list(s), workdir,
                          f"d{d}_{abs(hash((z, s))) % 10 ** 10}"): (z, s)
                for z, s in cands}
        for f in futs:
            z, s = futs[f]
            r = f.result()
            n_eval += 1
            fit = fitness(r)
            if best is None or fit < best[0]:
                best = (fit, z, s, r)
                print(f"[{n_eval}] ★ 신기록 실해 {fit}: ζ={z} s={[str(x) for x in s]} "
                      f"({time.time() - t0:.0f}s)", flush=True)
                if fit == 0:
                    return True
            elif n_eval % log_every == 0:
                print(f"[{n_eval}] 현 최고 {best[0]} (이번 {fit}) "
                      f"({time.time() - t0:.0f}s)", flush=True)
            if fit <= (best[0] + 2):
                frontier.append((z, s))
        return False

    # 부트스트랩: 무작위 배치
    if evaluate([rand_cand() for _ in range(min(40, budget))]):
        pass
    while n_eval < budget and best and best[0] > 0:
        if frontier and rng.random() < 0.7:
            z, s = frontier.pop(rng.randrange(len(frontier)))
            batch = neighbors(z, s)
        else:
            batch = [rand_cand() for _ in range(8)]
        if evaluate(batch):
            break
    ex.shutdown(wait=False)
    fit, z, s, r = best
    return {"d": d, "m": 4 * d - 5, "best_n_real": fit, "zeta": z,
            "s": [str(x) for x in s], "evals": n_eval,
            "elapsed_s": round(time.time() - t0, 1),
            "certified": fit == 0, **{k: r[k] for k in ("dim_flag",)}}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--d", type=int, required=True)
    ap.add_argument("--budget", type=int, default=600)
    ap.add_argument("--den", type=int, default=2)
    ap.add_argument("--smax", type=int, default=None)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--workers", type=int, default=6)
    args = ap.parse_args()
    workdir = Path(tempfile.mkdtemp(prefix=f"twoline_d{args.d}_"))
    res = search(args.d, budget=args.budget, den=args.den,
                 smax=args.smax or args.d, seed=args.seed,
                 workers=args.workers, workdir=workdir)
    print(json.dumps(res, indent=1))


if __name__ == "__main__":
    main()
