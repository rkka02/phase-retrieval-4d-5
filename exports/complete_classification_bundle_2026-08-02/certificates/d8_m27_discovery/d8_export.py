#!/usr/bin/env python3
"""기함 후보 (ζ=(−13+84i)/85, S004)의 exact rank_R L_A 계산 + 가우스 정수 프레임 내보내기."""
import json
from fractions import Fraction
from pathlib import Path

D, M = 8, 27
CR, CI, DEN = -13, 84, 85          # ζ = (−13+84i)/85
R_PTS = list(range(-7, 8))          # 15
S_PTS = [-7, -6, -5, -4, -3, -2, -1, 1, 3, 4, 6, 7]  # 12
assert CR * CR + CI * CI == DEN * DEN


class GQ:  # Gaussian rational (re, im) — Fraction 산술
    __slots__ = ("re", "im")

    def __init__(self, re, im=0):
        self.re, self.im = Fraction(re), Fraction(im)

    def __mul__(self, o):
        return GQ(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def conj(self):
        return GQ(self.re, -self.im)


def a_of(z: GQ):
    """a(z) = (1, z̄, …, z̄^{d−1})."""
    out, p = [], GQ(1)
    zc = z.conj()
    for _ in range(D):
        out.append(p)
        p = p * zc
    return out


ZETA = GQ(Fraction(CR, DEN), Fraction(CI, DEN))
cols = [a_of(GQ(r)) for r in R_PTS] + [a_of(ZETA * GQ(s)) for s in S_PTS]
assert len(cols) == M

# ── exact rank of hcoord measurement matrix (M × d²) ──
rows = []
for a in cols:
    P = [[a[i] * a[j].conj() for j in range(D)] for i in range(D)]
    row = [P[i][i].re for i in range(D)]
    for i in range(D):
        assert P[i][i].im == 0
        for j in range(i + 1, D):
            row += [2 * P[i][j].re, 2 * P[i][j].im]
    rows.append(row)

n = len(rows[0])
assert n == D * D
# Fraction 가우스 소거
rank, r = 0, 0
mat = [row[:] for row in rows]
for c in range(n):
    piv = next((i for i in range(r, M) if mat[i][c] != 0), None)
    if piv is None:
        continue
    mat[r], mat[piv] = mat[piv], mat[r]
    pv = mat[r][c]
    for i in range(M):
        if i != r and mat[i][c] != 0:
            f = mat[i][c] / pv
            mat[i] = [x - f * y for x, y in zip(mat[i], mat[r])]
    r += 1
    if r == M:
        break
rank = r
print(f"exact rank_R L_A = {rank} (기대 {M}) — {'OK' if rank == M else 'FAIL'}")

# ── 가우스 정수 프레임 (§15.6: 회전선 열 ×85⁷) ──
A_re = [[0] * M for _ in range(D)]
A_im = [[0] * M for _ in range(D)]
scale = DEN ** (D - 1)
for j, a in enumerate(cols):
    mul = 1 if j < len(R_PTS) else scale
    for i in range(D):
        re, im = a[i].re * mul, a[i].im * mul
        assert re.denominator == 1 and im.denominator == 1, (i, j)
        A_re[i][j], A_im[i][j] = int(re), int(im)

frame = {
    "name": "twoline-d8-m27",
    "d": D, "m": M, "orientation": "columns",
    "field": "Q(i) — 가우스 정수 (실선 15점 정수, 회전선 12점 ×85^7)",
    "source": "two-line 구성: r=-7..7, ζ=(-13+84i)/85, s=(-7,-6,-5,-4,-3,-2,-1,1,3,4,6,7). "
              "004 제안 후보(ζ=(-9+40i)/41, 같은 S — 실해 2로 기각)의 각(cos<0 소각) 이웃 탐색에서 발견 (2026-08-02)",
    "status": "표준 시스템(CONVENTION §15) EXACT: msolve 0차원·실해 0 + sympy 독립 재구축 일치. "
              "exact rank_R L_A = 27. 강건성: 같은 각의 양수구멍 21조합 전부 실해 0. "
              "주의 — PR(8) 확정은 two-line 환원 정리의 일반 d 정식화(중복도 포함) 후: 그 전까지 조건부 인증",
    "A_re": A_re, "A_im": A_im,
}
out = Path("/Users/mw/Desktop/phase-retrieval-d6/frames/frame_d8_m27_twoline.json")
out.write_text(json.dumps(frame, indent=1, ensure_ascii=False))
print("프레임 저장:", out)
print("최대 |성분| =", max(max(abs(x) for x in row) for row in A_re + A_im))
