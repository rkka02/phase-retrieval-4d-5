#!/usr/bin/env python3
"""Route G (kernel 좌표) exact 검증을 msolve로 실행하는 로컬 러너.

flat dump에는 원 패키지의 generate 스크립트가 없어, algebra.py + frameio shim으로
같은 시스템을 로컬에서 만들어 msolve에 넣는다 (2026-08-02).

시스템 (README의 Route G, kernel 표현):
  변수  q_1..q_s   (s = d² − m; exact 정수(LLL) kernel basis의 좌표)
  방정식 = 모든 3×3 minor의 실·허부 (Hermitian 대칭으로 중복 제거) + 구면 Σq²−1
0차원이고 REAL_COUNT=0이면 exact-certified PASS.

사용:
  python3 verifier/run_msolve_kernel.py frames/frame_d4_m11_exact.json
  python3 verifier/run_msolve_kernel.py <frame.json> --negative  # 음성 대조 기대
"""

from __future__ import annotations

import argparse
import itertools
import json
import re
import subprocess
import sys
import time
from pathlib import Path

import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from verifier.algebra import (hermitian_coordinates, integer_kernel_basis_matrix,
                              integer_primitive_poly, measurement_matrix,
                              poly_to_solver_string)
from verifier.frameio import load_convention_json, load_phaseverify_json


def build_kernel_system(frame):
    d = frame.d
    coords = hermitian_coordinates(d)
    L = measurement_matrix(frame, coords)          # (m, d²) exact QQ
    N = integer_kernel_basis_matrix(L)             # (d², s) 정수 LLL
    s = N.cols
    q = sp.symbols(" ".join(f"q{l+1}" for l in range(s)), real=True)
    if s == 1:
        q = (q,)
    subs = {coords.symbols[i]: sum(N[i, l] * q[l] for l in range(s))
            for i in range(len(coords.symbols))}
    Q = coords.matrix.subs(subs)

    eqs = []
    trip = list(itertools.combinations(range(d), 3))
    for a, I in enumerate(trip):
        for b, J in enumerate(trip):
            if b < a:
                continue                            # minor(J,I) = conj(minor(I,J))
            minor = sp.expand(Q.extract(list(I), list(J)).det())
            re_, im_ = sp.expand_complex(minor).as_real_imag()
            re_, im_ = sp.expand(re_), sp.expand(im_)
            eqs.append(re_)
            if a != b:
                eqs.append(im_)
            elif sp.simplify(im_) != 0:
                raise ArithmeticError("principal minor imaginary part nonzero")
    sphere = sum(v ** 2 for v in q) - 1
    eqs.append(sphere)
    polys = [integer_primitive_poly(e, q) for e in eqs]
    polys = [p for p in polys if not p.is_zero]
    return q, polys, {"s": s, "n_eqs": len(polys),
                      "kernel_basis_max_abs": max(abs(int(x)) for x in N)}


def write_msolve_input(q, polys, path: Path):
    lines = [",".join(str(v) for v in q), "0"]
    body = ",\n".join(poly_to_solver_string(p) for p in polys)
    path.write_text("\n".join(lines) + "\n" + body + "\n", encoding="utf-8")


def _parse_nested(t: str):
    """msolve 출력의 중첩 리스트를 파싱. 유리수는 문자열로 남긴다."""
    t = t.strip().rstrip(":").strip()
    pos = 0

    def parse():
        nonlocal pos
        while t[pos] in " \n\t,":
            pos += 1
        if t[pos] == "[":
            pos += 1
            items = []
            while True:
                while pos < len(t) and t[pos] in " \n\t,":
                    pos += 1
                if t[pos] == "]":
                    pos += 1
                    return items
                items.append(parse())
        m = re.match(r"-?\d+(\s*/\s*\d+(\^\d+)?)?(\.\d+)?([eE]-?\d+)?", t[pos:])
        if not m:
            raise ValueError(f"parse error at {pos}: {t[pos:pos+30]!r}")
        pos += m.end()
        return m.group(0)

    return parse()


def interpret_msolve(out_text: str, s_vars: int) -> dict:
    """반환: dim_flag, n_real. 형식: [dim, [nb, [sol...]]] — 빈 [] = 실해 0."""
    tree = _parse_nested(out_text)
    dim_flag = int(tree[0])                        # -1: 해 없음, 0: 0차원, 1: 양차원
    if dim_flag == -1:
        return {"dim_flag": dim_flag, "n_real": 0}
    if dim_flag == 1:
        return {"dim_flag": dim_flag, "n_real": None}
    inner = tree[1]
    sols = inner[1] if len(inner) >= 2 and isinstance(inner[1], list) else []
    return {"dim_flag": dim_flag, "n_real": len(sols)}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("frame")
    ap.add_argument("--out", default=None)
    ap.add_argument("--expect", choices=["pass", "fail", "none"], default="none")
    args = ap.parse_args()

    t0 = time.time()
    fp = Path(args.frame)
    raw = json.load(open(fp))
    frame = (load_phaseverify_json(fp) if raw.get("schema", "").startswith("phaseverify")
             else load_convention_json(fp))
    # 기본 경로: fastgen (정수 다항식 연산, d=6에서 sympy 대비 수천 배).
    # d=4에서 두 경로의 다항식 집합 일치 검증됨 (python3 -m verifier.fastgen).
    from verifier.fastgen import build_kernel_system_fast, write_msolve_input_fast
    varnames, polys_fast, meta = build_kernel_system_fast(frame)
    print(f"[system] d={frame.d} m={frame.m} s={meta['s']} eqs={meta['n_eqs']} "
          f"(kernel 정수기저 최대계수 {meta['kernel_basis_max_abs']}) "
          f"{time.time()-t0:.1f}s")

    outdir = Path("miner/out")
    outdir.mkdir(parents=True, exist_ok=True)
    stem = fp.stem + "_kernelG"
    ms_in = outdir / f"{stem}.ms"
    ms_out = outdir / f"{stem}.msout"
    write_msolve_input_fast(varnames, polys_fast, ms_in)

    t1 = time.time()
    r = subprocess.run(["msolve", "-f", str(ms_in), "-o", str(ms_out)],
                       capture_output=True, text=True, timeout=3600)
    wall = time.time() - t1
    out_text = ms_out.read_text() if ms_out.exists() else ""
    head = out_text.strip()[:120]
    print(f"[msolve] exit={r.returncode} wall={wall:.1f}s out[:120]={head!r}")

    info = interpret_msolve(out_text, meta["s"])
    if info["dim_flag"] == 1:
        verdict = "POSITIVE_DIMENSIONAL (이 표현으로는 미결정)"
    elif info["n_real"] == 0:
        verdict = "PASS: 0차원, REAL_COUNT=0 (exact)"
    else:
        verdict = f"REAL_SOLUTIONS: {info['n_real']}개 (후보 탈락)"
    print(f"[verdict] {verdict}")
    summary = {"frame": str(fp), "d": frame.d, "m": frame.m, **meta, **info,
               "msolve_wall_s": wall, "verdict": verdict, "status": "EXACT-CERTIFIED"
               if info["dim_flag"] == 0 else "INCONCLUSIVE"}
    (outdir / f"{stem}_summary.json").write_text(json.dumps(summary, indent=1))
    if args.expect == "pass":
        print("[expected] PASS ✓" if info.get("n_real") == 0 else "[expected] 기대와 다름!")
    if args.expect == "fail":
        print("[expected] 음성 대조가 실해를 찾음 ✓" if (info.get("n_real") or 0) > 0
              else "[expected] 기대와 다름!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
