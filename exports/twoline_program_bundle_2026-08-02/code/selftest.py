#!/usr/bin/env python3
"""번들 자체검증 — 이 번들만으로 (재)확인 가능한 것을 순서대로 실행한다.

  [1] d=6 (6,19) 정리 파라미터: 표준 시스템(§15) msolve 재풀이 → 0차원·실해 0
  [2] d=4 two-line: 같은 경로 → 실해 0  (T2③의 시스템 판정 절반;
      프레임 판정 절반은 run_msolve_kernel/run_msolve_charts_local로 별도 재현)
  [3] 음성 대조: d=4, ζ=4/5 → 실해 > 0 (기계가 고무도장이 아님을 확인)
  [4] d=5 패리티: 임의 (ζ,s) → 실해 ≥ 1 (Catalan(3)=5 홀수 — CONVENTION §15.5)
  [5] (선택) d=7 소규모 탐색 → '관찰' 최소값 재현. 하한 주장이 아니다.

사용:  python3 code/selftest.py [--skip-search]
요구:  python 3.10+, sympy, numpy, PATH에 msolve
"""
from __future__ import annotations

import argparse
import json
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from verifier.twoline_general import check_candidate            # noqa: E402
from verifier import twoline_fast as tf                         # noqa: E402


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--skip-search", action="store_true",
                    help="[5] d=7 탐색 관찰 재현을 건너뛴다")
    args = ap.parse_args()
    out = Path("out")
    out.mkdir(exist_ok=True)
    R: dict = {"started": time.strftime("%Y-%m-%d %H:%M:%S")}

    r = check_candidate(6, "24/25", (-5, -4, -3, -2, -1, 1, 3, 4), out)
    print("[1] d=6 정리 파라미터:", json.dumps(r), flush=True)
    R["d6_theorem"] = r
    assert r["certified"], "d=6 정리 재현 실패 — 환경(msolve/sympy)을 점검하라"

    r = check_candidate(4, "24/25", (-3, -2, -1, 1), out)
    print("[2] d=4 two-line:", json.dumps(r), flush=True)
    R["d4_twoline"] = r
    assert r["certified"], "d=4 재현 실패"

    r = check_candidate(4, "4/5", (-3, -2, -1, 1), out)
    print("[3] 음성 대조 ζ=4/5:", json.dumps(r), flush=True)
    R["d4_negative_control"] = r
    assert r["dim_flag"] == 0 and r["n_real"] > 0, "음성 대조가 실해를 못 찾음 — 이상"

    r = check_candidate(5, "24/25", (-4, -3, -2, -1, 1, 2), out)
    print("[4] d=5 패리티:", json.dumps(r), flush=True)
    R["d5_parity"] = r
    assert r["dim_flag"] == 0 and r["n_real"] >= 1, "패리티 정리와 모순 — 이상"

    if not args.skip_search:
        wd = Path(tempfile.mkdtemp(prefix="selftest_d7_"))
        res = tf.search(7, budget=400, den=2, smax=7, seed=20260802,
                        workers=6, workdir=wd)
        print("[5] d=7 탐색 관찰 (400평가):", json.dumps(res), flush=True)
        R["d7_search_observation"] = res

    (out / "selftest_summary.json").write_text(
        json.dumps(R, indent=1, ensure_ascii=False))
    print("SELFTEST OK →", out / "selftest_summary.json")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
