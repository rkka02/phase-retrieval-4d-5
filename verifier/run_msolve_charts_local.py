#!/usr/bin/env python3
"""Route C (principal 2×2 charts, kernel 좌표)를 msolve로 실행하는 로컬 러너.

Route G(전 minor + 구면)와 논리적으로 독립인 동일 판정 (verifier/README).
chart (r,s): det Q_{rs,rs} ≠ 0 위에서 rank≤2 ⟺ (d−2)² bordering minor = 0.
시스템: kernel 좌표 q + 보조변수 t,  방정식 = bordering minor 실·허부
        + 구면 Σq²−1 + t·det(B)−1  (chart 가역성 강제)
d=4: 6 charts, 각 6변수/6식. 전 chart REAL_COUNT=0 이면 PASS.
(완전성: rank≤2 비영 Hermitian은 가역 principal 2×2 block을 가지므로
 실해가 있다면 어느 chart에선가 잡힌다 — 원 패키지 docs의 완전성 증명 참조)
"""

from __future__ import annotations

import argparse
import itertools
import json
import subprocess
import sys
import time
from pathlib import Path

import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from verifier.algebra import (chart_rank_equations, hermitian_coordinates,
                              integer_kernel_basis_matrix, integer_primitive_poly,
                              measurement_matrix, poly_to_solver_string)
from verifier.frameio import load_convention_json, load_phaseverify_json
from verifier.run_msolve_kernel import interpret_msolve, write_msolve_input


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("frame")
    ap.add_argument("--expect", choices=["pass", "fail", "none"], default="none")
    args = ap.parse_args()
    t0 = time.time()
    fp = Path(args.frame)
    raw = json.load(open(fp))
    frame = (load_phaseverify_json(fp) if raw.get("schema", "").startswith("phaseverify")
             else load_convention_json(fp))
    d = frame.d
    coords = hermitian_coordinates(d)
    L = measurement_matrix(frame, coords)
    N = integer_kernel_basis_matrix(L)
    s = N.cols
    q = sp.symbols(" ".join(f"q{l+1}" for l in range(s)), real=True)
    t = sp.Symbol("t", real=True)
    subs = {coords.symbols[i]: sum(N[i, l] * q[l] for l in range(s))
            for i in range(len(coords.symbols))}
    print(f"[system] d={d} m={frame.m} s={s}, charts={d*(d-1)//2}")

    outdir = Path("miner/out")
    outdir.mkdir(exist_ok=True)
    results = {}
    all_pass = True
    for pair in itertools.combinations(range(d), 2):
        eqs, detB = chart_rank_equations(coords, pair)
        eqs_k = [sp.expand(e.subs(subs)) for e in eqs]
        detB_k = sp.expand(detB.subs(subs))
        sphere = sum(v ** 2 for v in q) - 1
        polys = [integer_primitive_poly(e, (*q, t)) for e in eqs_k]
        polys.append(integer_primitive_poly(sphere, (*q, t)))
        polys.append(integer_primitive_poly(t * detB_k - 1, (*q, t)))
        polys = [p for p in polys if not p.is_zero]
        stem = f"{fp.stem}_chart{pair[0]+1}{pair[1]+1}"
        ms_in, ms_out = outdir / f"{stem}.ms", outdir / f"{stem}.msout"
        write_msolve_input((*q, t), polys, ms_in)
        t1 = time.time()
        r = subprocess.run(["msolve", "-f", str(ms_in), "-o", str(ms_out)],
                           capture_output=True, text=True, timeout=3600)
        info = interpret_msolve(ms_out.read_text(), s + 1)
        results[f"{pair[0]+1}{pair[1]+1}"] = {**info, "wall_s": time.time() - t1}
        ok = info["dim_flag"] == 0 and info["n_real"] == 0
        all_pass &= ok
        print(f"  chart {pair[0]+1}{pair[1]+1}: dim_flag={info['dim_flag']} "
              f"n_real={info['n_real']} ({time.time()-t1:.1f}s) {'✓' if ok else '✗'}")
    verdict = ("ALL_CHARTS_PASS: REAL_COUNT=0 (exact)" if all_pass
               else "CHART_FAILURE_OR_INCONCLUSIVE")
    print(f"[verdict] {verdict}  (총 {time.time()-t0:.1f}s)")
    (outdir / f"{fp.stem}_charts_summary.json").write_text(json.dumps(
        {"frame": str(fp), "charts": results, "all_pass": all_pass,
         "verdict": verdict, "status": "EXACT-CERTIFIED" if all_pass else "INCONCLUSIVE"},
        indent=1))
    if args.expect == "pass":
        print("[expected] PASS ✓" if all_pass else "[expected] 기대와 다름!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
