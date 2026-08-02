"""빠른 exact 시스템 생성기 — sympy 심볼릭 전개를 정수 다항식 연산으로 대체.

배경 (2026-08-02 프로브): d=6 Route G kernel 시스템을 sympy로 전개하면
400개 3×3 minor의 심볼릭 det/expand에 50분 이상 걸린다. 여기서는 같은 것을
직접 계산한다:

  Q(q)[i][j] = Σ_l B_l[i][j]·q_l   — 각 성분이 가우스 정수 계수의 1차형식
  minor = Leibniz 6항, 1차형식 3개의 곱 = 3차 다항식 (dict 표현)

계수는 python int (LLL 기저 계수가 10³⁶을 넘을 수 있어 int64 불가).
검증: d=4에서 sympy 경로(run_msolve_kernel의 build_kernel_system)와
다항식 집합이 정규화 후 완전히 일치함을 확인하고 사용한다 (validate_d4).
"""

from __future__ import annotations

import itertools
import sys
from math import gcd
from pathlib import Path

import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from verifier.algebra import (hermitian_coordinates, integer_kernel_basis_matrix,
                              measurement_matrix)

# 다항식: dict[ tuple(지수 s개) -> (re:int, im:int) ]


def lin_mul(a: dict, b: dict) -> dict:
    out: dict = {}
    for ma, (ra, ia) in a.items():
        for mb, (rb, ib) in b.items():
            m = tuple(x + y for x, y in zip(ma, mb))
            re = ra * rb - ia * ib
            im = ra * ib + ia * rb
            if m in out:
                r0, i0 = out[m]
                out[m] = (r0 + re, i0 + im)
            else:
                out[m] = (re, im)
    return out


def poly_add(a: dict, b: dict, sign: int = 1) -> dict:
    for m, (rb, ib) in b.items():
        if m in a:
            r0, i0 = a[m]
            a[m] = (r0 + sign * rb, i0 + sign * ib)
        else:
            a[m] = (sign * rb, sign * ib)
    return a


_PERMS3 = [((0, 1, 2), 1), ((1, 2, 0), 1), ((2, 0, 1), 1),
           ((0, 2, 1), -1), ((2, 1, 0), -1), ((1, 0, 2), -1)]


def det3_linforms(L):
    """L[a][b] = 1차형식 dict. 반환: 3차 다항식 dict."""
    out: dict = {}
    for perm, sgn in _PERMS3:
        prod = lin_mul(lin_mul(L[0][perm[0]], L[1][perm[1]]), L[2][perm[2]])
        poly_add(out, prod, sgn)
    return {m: c for m, c in out.items() if c != (0, 0)}


def _normalize_int_poly(mono_coeff: dict) -> dict | None:
    """정수 content 제거 + 선행계수 양수 (integer_primitive_poly와 동일 규약)."""
    items = {m: c for m, c in mono_coeff.items() if c != 0}
    if not items:
        return None
    g = 0
    for c in items.values():
        g = gcd(g, abs(c))
    if g > 1:
        items = {m: c // g for m, c in items.items()}
    lead = max(items)          # sympy Poly와 같은 grevlex는 아니어도 결정론이면 충분
    if items[lead] < 0:
        items = {m: -c for m, c in items.items()}
    return items


def poly_string(items: dict, varnames) -> str:
    parts = []
    for m in sorted(items.keys(), reverse=True):
        c = items[m]
        factors = []
        for name, e in zip(varnames, m):
            if e == 1:
                factors.append(name)
            elif e > 1:
                factors.append(f"{name}^{e}")
        mono = "*".join(factors)
        a = abs(c)
        body = (mono if a == 1 and mono else (f"{a}*{mono}" if mono else str(a)))
        sign = "-" if c < 0 else "+"
        parts.append(body if not parts and sign == "+" else
                     (f"-{body}" if not parts else f"{sign}{body}"))
    return "".join(parts)


def build_kernel_system_fast(frame):
    """반환: (varnames, [poly dict(실수계수)], meta). run_msolve_kernel과 같은 시스템."""
    d = frame.d
    coords = hermitian_coordinates(d)
    L = measurement_matrix(frame, coords)
    N = integer_kernel_basis_matrix(L)
    s = N.cols
    zero = ((0,) * s)

    # B_l 복원: coords 순서 (x_pairs: i<=j 사전순, 그 뒤 y_pairs i<j)
    x_pairs = [(i, j) for i in range(d) for j in range(i, d)]
    y_pairs = [(i, j) for i in range(d) for j in range(i + 1, d)]
    # Q[i][j] 1차형식: dict{단위지수: (re,im)}
    unit = lambda l: tuple(1 if k == l else 0 for k in range(s))
    Q = [[dict() for _ in range(d)] for _ in range(d)]
    for idx, (i, j) in enumerate(x_pairs):
        for l in range(s):
            c = int(N[idx, l])
            if c == 0:
                continue
            poly_add(Q[i][j], {unit(l): (c, 0)})
            if i != j:
                poly_add(Q[j][i], {unit(l): (c, 0)})
    off0 = len(x_pairs)
    for k, (i, j) in enumerate(y_pairs):
        for l in range(s):
            c = int(N[off0 + k, l])
            if c == 0:
                continue
            poly_add(Q[i][j], {unit(l): (0, c)})
            poly_add(Q[j][i], {unit(l): (0, -c)})

    varnames = [f"q{l+1}" for l in range(s)]
    polys = []
    trip = list(itertools.combinations(range(d), 3))
    for a, I in enumerate(trip):
        for b, J in enumerate(trip):
            if b < a:
                continue
            sub = [[Q[I[r]][J[c]] for c in range(3)] for r in range(3)]
            det = det3_linforms(sub)
            re_p = _normalize_int_poly({m: c[0] for m, c in det.items()})
            im_p = _normalize_int_poly({m: c[1] for m, c in det.items()})
            if re_p:
                polys.append(re_p)
            if a != b and im_p:
                polys.append(im_p)
            if a == b and im_p:
                raise ArithmeticError("principal minor 허수부가 0이 아님")
    sphere = {tuple(2 if k == l else 0 for k in range(s)): 1 for l in range(s)}
    sphere[zero] = -1
    polys.append(sphere)
    meta = {"s": s, "n_eqs": len(polys),
            "kernel_basis_max_abs": max(abs(int(x)) for x in N)}
    return varnames, polys, meta


def write_msolve_input_fast(varnames, polys, path: Path):
    lines = [",".join(varnames), "0"]
    body = ",\n".join(poly_string(p, varnames) for p in polys)
    path.write_text("\n".join(lines) + "\n" + body + "\n", encoding="utf-8")


def validate_d4():
    """sympy 경로와 다항식 집합 일치 확인 (Vinzant 프레임)."""
    import time
    from verifier.frameio import load_convention_json
    from verifier.run_msolve_kernel import build_kernel_system
    from verifier.algebra import poly_to_solver_string
    frame = load_convention_json("frames/frame_d4_m11_exact.json")
    t0 = time.time()
    q, polys_sym, _ = build_kernel_system(frame)
    t_sym = time.time() - t0
    t0 = time.time()
    varnames, polys_fast, _ = build_kernel_system_fast(frame)
    t_fast = time.time() - t0
    set_sym = set()
    for p in polys_sym:
        # sympy Poly → {지수: 계수}
        d_ = {}
        for mono, coeff in p.terms():
            d_[tuple(mono)] = int(coeff)
        n = _normalize_int_poly(d_)
        set_sym.add(frozenset(n.items()))
    set_fast = {frozenset(p.items()) for p in polys_fast}
    same = set_sym == set_fast
    print(f"[validate d4] sympy {t_sym:.1f}s vs fast {t_fast:.2f}s | "
          f"다항식 집합 일치: {same} ({len(set_sym)} vs {len(set_fast)})")
    return same


if __name__ == "__main__":
    ok = validate_d4()
    raise SystemExit(0 if ok else 1)
