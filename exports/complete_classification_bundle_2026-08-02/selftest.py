#!/usr/bin/env python3
"""번들 자체시험 — 번들 내 파일만 사용. msolve는 있으면 [4]까지, 없으면 [1-3]."""
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).parent
sys.path.insert(0, str(HERE / "certificates" / "even_escape_theoremE"))

# [1] T7 패리티 검산 (theory 스크립트를 번들 경로에서 실행)
r = subprocess.run([sys.executable, str(HERE / "theorems/T7_parity_2q1/check_parity_2q1.py")],
                   capture_output=True, text=True)
assert "ALL_PARITY_CHECKS_PASSED" in r.stdout, r.stdout[-500:]
print("[1] T7 parity checks: PASS")

# [2] character 컴파일러 자기검증 (χ(1^2n)=Catalan + approach_4 4건)
r = subprocess.run([sys.executable, str(HERE / "theorems/NEXT_character_killing/character_compiler.py")],
                   capture_output=True, text=True)
assert "CHARACTER_COMPILER_ALL_CHECKS_PASSED" in r.stdout, r.stdout[-500:]
print("[2] character compiler self-checks: PASS")

# [3] 사다리 방출기 회귀: d=8, N=6 → 기함 정본과 정규화 다항식 집합 일치
from ladder_walk import build_standard, emit_ms          # noqa: E402
import canon_cmp                                          # noqa: E402
v, e, t, S = build_standard(8, 6)
assert t == (-13, 84, 85)
out = HERE / "_selftest_d8N6.ms"
emit_ms(v, e, out)
ref = HERE / "certificates/d8_m27_discovery/tl_sweep_84_85neg.ms"
A, B = canon_cmp.canon_set(str(out)), canon_cmp.canon_set(str(ref))
assert A == B, "canonical mismatch"
out.unlink()
print("[3] ladder emitter vs canonical d8@N6: CANONICAL MATCH")

# [4] msolve 있으면: d=6 사다리 N=3 (T1의 각) 실해 0 재실행
if shutil.which("msolve"):
    import re
    v, e, t, S = build_standard(6, 3)
    ms = HERE / "_selftest_d6N3.ms"
    emit_ms(v, e, ms)
    mo = ms.with_suffix(".msout")
    subprocess.run(["msolve", "-f", str(ms), "-o", str(mo)], check=True)
    txt = mo.read_text()
    assert re.match(r"\[0,\s*\[1,\s*\[\s*\]", txt.replace("\n", " ")), txt[:80]
    ms.unlink(); mo.unlink()
    print("[4] msolve d=6 ladder N=3: 0-dim, 0 real — PASS")
else:
    print("[4] msolve 미설치 — 건너뜀 (설치 시 exact 재검증 가능)")

print("BUNDLE_SELFTEST_ALL_PASSED")
