#!/usr/bin/env python3
"""004의 d=8, m=27 후보 exact 검증 + cos<0 각 계열 속사 탐색."""
import json
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, "/Users/mw/Desktop/phase-retrieval-d6")
from verifier import twoline_fast as tf  # noqa: E402

# 피타고라스 각 확장 — cos<0 계열 (004 후보 포함). (cos, sin), cos²+sin²=1 확인됨.
NEW = {
    "40/41neg": (Fraction(-9, 41), Fraction(40, 41)),     # ← 004 후보
    "21/29neg": (Fraction(-20, 29), Fraction(21, 29)),
    "12/13neg": (Fraction(-5, 13), Fraction(12, 13)),
    "15/17neg": (Fraction(-8, 17), Fraction(15, 17)),
    "35/37neg": (Fraction(-12, 37), Fraction(35, 37)),
    "63/65neg": (Fraction(-16, 65), Fraction(63, 65)),
    "56/65neg": (Fraction(-33, 65), Fraction(56, 65)),
    "84/85neg": (Fraction(-13, 85), Fraction(84, 85)),
    "77/85neg": (Fraction(-36, 85), Fraction(77, 85)),
    "99/101neg": (Fraction(-20, 101), Fraction(99, 101)),
    "60/61neg": (Fraction(-11, 61), Fraction(60, 61)),
    "45/53neg": (Fraction(-28, 53), Fraction(45, 53)),
    "55/73neg": (Fraction(-48, 73), Fraction(55, 73)),
    "72/97neg": (Fraction(-65, 97), Fraction(72, 97)),
    "80/89neg": (Fraction(-39, 89), Fraction(80, 89)),
    "4/5neg2": (Fraction(-3, 5), Fraction(4, 5)),
}
for name, (c, s) in NEW.items():
    assert c * c + s * s == 1, name
tf.ZETAS.update(NEW)

S004 = [Fraction(x) for x in (-7, -6, -5, -4, -3, -2, -1, 1, 3, 4, 6, 7)]
WD = Path(__file__).parent / "d8_ms"
WD.mkdir(exist_ok=True)


def rc(zeta, s_pts, tag):
    r = tf.real_count(8, zeta, list(s_pts), WD, tag, timeout=300)
    return {"zeta": zeta, "s": [str(x) for x in s_pts], **{k: r[k] for k in ("dim_flag", "n_real", "wall_s")}}


t0 = time.time()
# [A] 004 후보 단독 — 최우선
a = rc("40/41neg", S004, "cand004")
print("[A] 004 후보 ζ=(-9+40i)/41:", json.dumps(a), flush=True)

# [B] 같은 S, cos<0 각 전체 스윕 (기존 양수-cos 5각은 이미 이 S 패턴 전패 기록 있음)
angles = list(NEW.keys())
res = []
with ThreadPoolExecutor(max_workers=6) as ex:
    futs = {ex.submit(rc, z, S004, f"sweep_{z.replace('/', '_')}"): z for z in angles if z != "40/41neg"}
    for f in futs:
        r = f.result()
        res.append(r)
        flag = "  ★★★ 실해 0!" if (r["dim_flag"] == 0 and r["n_real"] == 0) else ""
        print(f"[B] ζ={r['zeta']}: dim={r['dim_flag']} 실해 {r['n_real']} ({r['wall_s']:.2f}s){flag}", flush=True)

res.sort(key=lambda r: (r["dim_flag"] != 0, r["n_real"]))
out = {"candidate_004": a, "angle_sweep_same_S": res, "elapsed_s": round(time.time() - t0, 1)}
Path(__file__).with_name("d8_verify_A_B.json").write_text(json.dumps(out, indent=1))
print(f"\n[A+B 완료] {time.time()-t0:.0f}s — 최선: "
      + json.dumps(min([a] + res, key=lambda r: (r["dim_flag"] != 0, r["n_real"]))), flush=True)
