#!/usr/bin/env python3
"""Exact/combinatorial verification of Theorem F.

The mod-2 Pieri recurrence computes powers of the Pluecker hyperplane class
on Gr_R(2,d).  The script verifies the closed height formula through a chosen
range and supplies an exact rational bivector-rank routine.
"""
from __future__ import annotations
import argparse, json, math
from fractions import Fraction
from pathlib import Path
from typing import Iterable, Sequence


def catalan(n: int) -> int:
    return math.comb(2*n, n)//(n+1)


def predicted_height(d: int) -> int:
    if d < 3:
        raise ValueError('d must be >=3')
    q=(d-1).bit_length()-1
    return (1 << (q+1))-2


def pieri_layers(d: int):
    """Supports with odd coefficient in x^k, shapes (a,b) in 2 x (d-2)."""
    n=d-2
    cur={(0,0)}
    yield cur
    for _k in range(1,2*n+1):
        nxt=set()
        for a,b in cur:
            if a<n:
                sh=(a+1,b)
                if sh in nxt:nxt.remove(sh)
                else:nxt.add(sh)
            if b<a and b<n:
                sh=(a,b+1)
                if sh in nxt:nxt.remove(sh)
                else:nxt.add(sh)
        cur=nxt
        yield cur


def computed_height(d: int) -> int:
    h=0
    for k,support in enumerate(pieri_layers(d)):
        if support:h=k
    return h


def two_row_tableaux(a:int,b:int)->int:
    if not (a>=b>=0):raise ValueError
    k=a+b
    return math.comb(k,b)-(math.comb(k,b-1) if b else 0)


def rational_rank(rows: Sequence[Sequence[Fraction]]) -> int:
    if not rows:return 0
    A=[list(map(Fraction,row)) for row in rows]
    m,n=len(A),len(A[0]); r=0
    for c in range(n):
        p=next((i for i in range(r,m) if A[i][c]),None)
        if p is None:continue
        A[r],A[p]=A[p],A[r]
        z=A[r][c]; A[r]=[v/z for v in A[r]]
        for i in range(m):
            if i!=r and A[i][c]:
                z=A[i][c]; A[i]=[A[i][j]-z*A[r][j] for j in range(n)]
        r+=1
        if r==m:break
    return r


def bivector_row(real: Sequence[Fraction], imag: Sequence[Fraction]):
    if len(real)!=len(imag):raise ValueError('length mismatch')
    return [real[p]*imag[q]-real[q]*imag[p]
            for p in range(len(real)) for q in range(p+1,len(real))]


def bivector_rank(columns: Iterable[tuple[Sequence[Fraction],Sequence[Fraction]]])->int:
    return rational_rank([bivector_row(a,b) for a,b in columns])


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--dmax',type=int,default=256)
    ap.add_argument('--out',type=Path)
    args=ap.parse_args()
    rows=[]
    for d in range(3,args.dmax+1):
        hp=predicted_height(d); hc=computed_height(d)
        assert hp==hc,(d,hp,hc)
        n=d-2; q=(d-1).bit_length()-1; M=1<<q
        assert n>=M-1 and n<=2*M-2
        assert catalan(M-1)%2==1
        K=2*M-1
        fitting=[]
        for b in range(1,K//2+1):
            a=K-b
            if n>=a>=b:
                val=two_row_tableaux(a,b)
                assert val%2==0
                fitting.append((a,b))
        rows.append({'d':d,'dimension':2*n,'height':hc,'required_bivector_rank':hc+1,
                     'first_zero_power':hc+1,'n_fitting_shapes_at_first_zero':len(fitting)})
    report={'status':'EXACT_COMBINATORIAL_CHECK_PASSED','dmax':args.dmax,'rows':rows}
    text=json.dumps(report,indent=2)+'\n'
    if args.out:args.out.write_text(text)
    print(text,end='')

if __name__=='__main__':main()
