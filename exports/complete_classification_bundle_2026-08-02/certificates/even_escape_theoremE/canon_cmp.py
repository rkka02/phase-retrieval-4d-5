"""두 msolve 입력(.ms)의 다항식 집합을 내용-정규화하여 비교.
정규화: 각 다항식을 단항식 dict로 파싱 → 정수 content로 나눔 → 사전순 최소
단항식의 계수 부호를 +로 고정 → frozenset of (monomial, coeff) 튜플."""
import re, sys
from fractions import Fraction
from math import gcd
from functools import reduce

def parse_ms(path):
    txt = open(path).read()
    lines = txt.split("\n")
    varline = lines[0].strip()
    # char line = lines[1]; polys start line 2, comma-separated (trailing comma per poly)
    body = "\n".join(lines[2:])
    polys = [p.strip() for p in body.split(",\n") if p.strip()]
    # last poly may end with plain newline (no comma)
    return varline.split(","), polys

TERM_RE = re.compile(r"(?=[+-])")

def poly_to_dict(s):
    s = s.replace(" ", "").rstrip(",")
    if not s.startswith(("+", "-")):
        s = "+" + s
    d = {}
    for term in filter(None, TERM_RE.split(s)):
        sign = 1 if term[0] == "+" else -1
        term = term[1:]
        coeff = 1
        mono = []
        for factor in term.split("*"):
            if re.fullmatch(r"\d+", factor):
                coeff *= int(factor)
            else:
                m = re.fullmatch(r"([A-Za-z_]\w*)\^?(\d+)?", factor)
                assert m, f"bad factor {factor!r} in {term!r}"
                mono.append((m.group(1), int(m.group(2) or 1)))
        mono.sort()
        key = tuple(mono)
        d[key] = d.get(key, 0) + sign * coeff
    return {k: v for k, v in d.items() if v != 0}

def canon(d):
    c = reduce(gcd, (abs(v) for v in d.values()))
    lead = min(d.keys())
    sgn = 1 if d[lead] > 0 else -1
    return frozenset((k, v * sgn // c) for k, v in d.items())

def canon_set(path):
    _, polys = parse_ms(path)
    return {canon(poly_to_dict(p)) for p in polys}

if __name__ == "__main__":
    a, b = sys.argv[1], sys.argv[2]
    A, B = canon_set(a), canon_set(b)
    print(f"{a}: {len(A)} polys   {b}: {len(B)} polys")
    if A == B:
        print("CANONICAL MATCH: 다항식 집합 완전 일치")
    else:
        print(f"MISMATCH: only-in-A {len(A-B)}, only-in-B {len(B-A)}")
