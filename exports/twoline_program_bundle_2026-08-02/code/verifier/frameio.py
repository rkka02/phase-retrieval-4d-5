"""로컬 최소 shim — algebra.py가 요구하는 ExactFrame.

원 패키지 phaseverify.frameio의 축소판이다. 이 레포의 flat dump에는 패키지
본체가 없어서, algebra.py를 로컬에서 실행하는 데 필요한 만큼만 재구현했다.
(2026-08-02, run_msolve_kernel.py에서 사용)

vectors: 각 원소는 sympy 수 (정확 Gaussian rational)의 튜플, 열벡터 하나.
"""

from __future__ import annotations

from dataclasses import dataclass

import sympy as sp


@dataclass(frozen=True)
class ExactFrame:
    name: str
    d: int
    vectors: tuple  # tuple of tuples of sympy numbers, each inner tuple = one column

    @property
    def m(self) -> int:
        return len(self.vectors)


def load_phaseverify_json(path: str) -> ExactFrame:
    """phaseverify.exact_frame.v1 형식 ([re, im] 쌍의 열 목록)."""
    import json
    data = json.load(open(path))
    cols = []
    for col in data["columns"]:
        cols.append(tuple(sp.Integer(re) + sp.I * sp.Integer(im) for re, im in col))
    return ExactFrame(name=data.get("name", "frame"), d=int(data["d"]),
                      vectors=tuple(cols))


def load_convention_json(path: str) -> ExactFrame:
    """CONVENTION §21 형식 (A_re/A_im 행렬)."""
    import json
    data = json.load(open(path))
    d, m = int(data["d"]), int(data["m"])
    Are, Aim = data["A_re"], data["A_im"]
    cols = []
    for j in range(m):
        cols.append(tuple(sp.Integer(Are[i][j]) + sp.I * sp.Integer(Aim[i][j])
                          for i in range(d)))
    return ExactFrame(name=data.get("name", "frame"), d=d, vectors=tuple(cols))
