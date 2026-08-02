#!/usr/bin/env python3
"""결함-1 full-flip p12 시스템 독립 재구축 (claude-code, Fraction-exact, sympy 미사용).

approach_2의 generate_split_9plus1_systems.py와 완전 독립인 구현 — 교차검증용.
표기: CONVENTION v2.1 §15.7. 차트 u=(1,0,a3..ad), v=(0,1,b3..bd), p12=1, 보조변수 tau.

용법:
  rebuild_split_p12.py D  c1,s1,q1  c2,s2,q2  "s_1,...,s_{2d-5}"  SSTAR  OUT.ms
"""
import sys
from fractions import Fraction
from math import gcd, lcm


def zeta_sins(c, s, q, kmax):
    """sin(k·argζ) = Im(ζ^k), ζ=(c+si)/q — 유리수 exact."""
    re, im = Fraction(c, q), Fraction(s, q)
    zr, zi = Fraction(1), Fraction(0)
    out = {}
    for k in range(1, kmax + 1):
        zr, zi = zr * re - zi * im, zr * im + zi * re
        out[k] = zi
    return out


def g_coeffs(S):
    """Π_{s∈S}(t−s)의 오름차순 계수 g_0..g_{|S|}."""
    g = [Fraction(1)]
    for s in S:
        ns = [Fraction(0)] * (len(g) + 1)
        for j, c in enumerate(g):
            ns[j + 1] += c
            ns[j] -= Fraction(s) * c
        g = ns
    return g


def dn(n, sins, d):
    """d_n = Σ_{p<q, p+q=n+2} sin((q−p)φ)·p_pq 를 차트 좌표의 단항식 dict로."""
    E = {}

    def add(mono, c):
        if c:
            k = tuple(sorted(mono))
            E[k] = E.get(k, Fraction(0)) + c
            if not E[k]:
                del E[k]

    for p in range(1, d + 1):
        q = n + 2 - p
        if not (p < q <= d):
            continue
        c = sins[q - p]
        if p == 1 and q == 2:
            add((), c)                      # p12 = 1 (차트 상수)
        elif p == 1:
            add((f"b{q}",), c)              # p1q = βq
        elif p == 2:
            add((f"a{q}",), -c)             # p2q = −αq
        else:
            add((f"a{p}", f"b{q}"), c)      # ppq = αpβq − αqβp
            add((f"a{q}", f"b{p}"), -c)
    return E


def scale(E, c):
    return {k: v * c for k, v in E.items()} if c else {}


def acc(E, mono, c):
    if not c:
        return
    k = tuple(sorted(mono))
    E[k] = E.get(k, Fraction(0)) + c
    if not E[k]:
        del E[k]


def build_system(d, z1, z2, S, sstar):
    assert len(S) == 2 * d - 5 and len(set(S)) == len(S) and 0 not in S and sstar != 0
    sins1 = zeta_sins(*z1, d - 1)
    sins2 = zeta_sins(*z2, d - 1)
    assert all(sins1.values()) and all(sins2.values()), "비공명 위반 (sin kφ = 0)"
    g = g_coeffs(S)

    def gc(j):
        return g[j] if 0 <= j < len(g) else Fraction(0)

    eqs = []
    for n in range(2, 2 * d - 2):           # n = 2 .. 2d−3
        E = scale(dn(n, sins1, d), g[0])
        acc(E, (), -sins1[1] * gc(n - 1))
        acc(E, ("tau",), -sins1[1] * gc(n - 2))
        eqs.append(E)
    # 제2회전선 평가식: Σ_{n=1}^{2d−3} d_n^{(2)} (s*)^n = 0
    E2 = {}
    for n in range(1, 2 * d - 2):
        for k, v in scale(dn(n, sins2, d), Fraction(sstar) ** n).items():
            E2[k] = E2.get(k, Fraction(0)) + v
            if not E2[k]:
                del E2[k]
    eqs.append(E2)

    varnames = [f"a{k}" for k in range(3, d + 1)] + [f"b{k}" for k in range(3, d + 1)] + ["tau"]
    assert len(eqs) == len(varnames) == 2 * d - 3
    return varnames, eqs


def integerize(E):
    den = lcm(*(v.denominator for v in E.values()))
    ints = {k: int(v * den) for k, v in E.items()}
    g0 = gcd(*(abs(v) for v in ints.values()))
    return {k: v // g0 for k, v in ints.items()}


def fmt_poly(E):
    terms = []
    for mono in sorted(E.keys(), key=lambda m: (len(m), m)):
        c = E[mono]
        body = "*".join(mono)
        mag = abs(c)
        if body:
            t = f"{mag}*{body}" if mag != 1 else body
        else:
            t = str(mag)
        terms.append(("-" if c < 0 else "+") + t)
    s = "".join(terms)
    return s[1:] if s.startswith("+") else s


def main():
    d = int(sys.argv[1])
    z1 = tuple(int(x) for x in sys.argv[2].split(","))
    z2 = tuple(int(x) for x in sys.argv[3].split(","))
    S = [int(x) for x in sys.argv[4].split(",")]
    sstar = int(sys.argv[5])
    out = sys.argv[6]
    varnames, eqs = build_system(d, z1, z2, S, sstar)
    text = ",".join(varnames) + "\n0\n" + ",\n".join(fmt_poly(integerize(E)) for E in eqs) + "\n"
    open(out, "w").write(text)
    print(f"{out}: vars {len(varnames)}, eqs {len(eqs)}")


if __name__ == "__main__":
    main()
