#!/usr/bin/env python3
"""ζ_N 공명-사다리 워크 — 표준 시스템(§15.4) 독립 방출 + msolve.

Theorem E(005 approach_3)의 punctured chamber 예측을 우리 코드 경로로 교차검증.
ζ_N = (−(2N+1) + 2N(N+1)i)/(2N²+2N+1), holes (2,5) (d=4는 (1,2)).

용법: ladder_walk.py D N_FROM N_TO OUTDIR
"""
import json
import re
import subprocess
import sys
import time
from fractions import Fraction
from math import gcd, lcm
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from rebuild_split_p12 import zeta_sins, g_coeffs, dn, scale, acc, integerize, fmt_poly


def build_standard(d, N):
    holes = (1, 2) if d == 4 else (2, 5)
    S = list(range(-(d - 1), 0)) + [j for j in range(1, d) if j not in holes]
    assert len(S) == 2 * d - 4
    q = 2 * N * N + 2 * N + 1
    c, s = -(2 * N + 1), 2 * N * (N + 1)
    assert c * c + s * s == q * q
    sins = zeta_sins(c, s, q, d - 1)
    assert all(sins.values()), f"공명: sin(kφ)=0 발생 N={N}"
    g = g_coeffs(S)
    eqs = []
    for n in range(2, 2 * d - 2):
        E = scale(dn(n, sins, d), g[0])
        acc(E, (), -sins[1] * g[n - 1])
        eqs.append(E)
    varnames = [f"a{k}" for k in range(3, d + 1)] + [f"b{k}" for k in range(3, d + 1)]
    assert len(eqs) == len(varnames) == 2 * d - 4
    return varnames, eqs, (c, s, q), S


def emit_ms(varnames, eqs, path):
    text = ",".join(varnames) + "\n0\n" + ",\n".join(fmt_poly(integerize(E)) for E in eqs) + "\n"
    Path(path).write_text(text)


def parse_msout(txt):
    if txt.startswith("[-1]"):
        return {"dim": -1, "n_real": 0}
    m = re.match(r"\[(-?\d+),\s*\[(\d+),\s*\[", txt.replace("\n", " "))
    dim = int(m.group(1)) if m else None
    body = txt.split("[", 3)[-1]
    n_real = 0
    if not re.match(r"^\s*\]", body):
        depth, groups = 0, 0
        for ch in body:
            if ch == "[":
                depth += 1
            elif ch == "]":
                if depth == 0:
                    break
                depth -= 1
                if depth == 0:
                    groups += 1
        n_real = groups
    return {"dim": dim, "n_real": n_real}


def main():
    d, n_from, n_to = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    outdir = Path(sys.argv[4])
    outdir.mkdir(parents=True, exist_ok=True)
    rows = []
    for N in range(n_from, n_to + 1):
        varnames, eqs, triple, S = build_standard(d, N)
        ms = outdir / f"ladder_d{d}_N{N}.ms"
        emit_ms(varnames, eqs, ms)
        t0 = time.time()
        out = ms.with_suffix(".msout")
        subprocess.run(["msolve", "-t", "8", "-f", str(ms), "-o", str(out)], check=True)
        r = parse_msout(out.read_text())
        r.update({"d": d, "N": N, "zeta": triple, "wall_s": round(time.time() - t0, 1)})
        rows.append(r)
        print(r, flush=True)
    (outdir / f"ladder_d{d}_summary.json").write_text(json.dumps(rows, indent=2))


if __name__ == "__main__":
    main()
