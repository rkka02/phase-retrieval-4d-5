#!/usr/bin/env python3
"""Generate exact two-line instances from the all-even resonant family.

For even d, Theorem E proves that for all sufficiently large N the generated
frame is phase retrievable.  A particular finite N is a CANDIDATE until either
an exact real-root computation certifies it or an explicit quantitative N0 is
available.

Default S for d>=6:
  {-D,...,-1} union ({1,...,D} minus {2,5}), D=d-1.
For d=4 use omit={2,3}.

zeta_N = (-(2N+1) + 2N(N+1)i)/(2N^2+2N+1).
"""
from __future__ import annotations
import argparse, hashlib, json, math
from fractions import Fraction
from pathlib import Path
import sympy as sp


def primitive_poly(expr, variables):
    expr=sp.together(sp.expand(expr)); num=sp.expand(expr.as_numer_denom()[0])
    p=sp.Poly(num,*variables,domain=sp.QQ);_,p=p.primitive()
    if p.LC()<0:p=-p
    return p

def zeta_data(N:int):
    q=2*N*N+2*N+1; c=-(2*N+1); s=2*N*(N+1)
    assert c*c+s*s==q*q
    return c,s,q

def build_system(d:int,N:int,omit:tuple[int,int]):
    D=d-1;cnum,snum,qden=zeta_data(N)
    zeta=sp.Rational(cnum,qden)+sp.I*sp.Rational(snum,qden)
    sins=[sp.Rational(sp.im(sp.expand(zeta**k))) for k in range(1,D+1)]
    a=sp.symbols(f'a3:{d+1}');b=sp.symbols(f'b3:{d+1}');variables=tuple(a)+tuple(b)
    def u(i):return sp.Integer(1) if i==1 else sp.Integer(0) if i==2 else a[i-3]
    def v(i):return sp.Integer(0) if i==1 else sp.Integer(1) if i==2 else b[i-3]
    def pc(i,j):return sp.expand(u(i)*v(j)-u(j)*v(i))
    S=list(range(-D,0))+[k for k in range(1,D+1) if k not in omit]
    if len(S)!=2*d-4:raise ValueError(f'omit {omit} must be two distinct values in 1..{D}')
    t=sp.Symbol('t');gp=sp.Poly(sp.prod(t-r for r in S),t,domain=sp.QQ)
    g=[sp.Rational(gp.nth(k)) for k in range(2*d-3)]
    eqs=[]
    for n in range(2,2*d-2):
        dn=0
        for i in range(1,d+1):
            j=n+2-i
            if i<j<=d:dn+=sins[j-i-1]*pc(i,j)
        eqs.append(primitive_poly(g[0]*dn-g[n-1]*sins[0],variables))
    return variables,eqs,S,(cnum,snum,qden)

def write_msolve(path,variables,eqs):
    with path.open('w',encoding='utf-8') as f:
        f.write(','.join(map(str,variables))+'\n0\n')
        f.write(',\n'.join(sp.sstr(p.as_expr()).replace('**','^') for p in eqs)+'\n')

def frame_columns(d,N,S):
    D=d-1;c,s,q=zeta_data(N);base=sp.Integer(c)-sp.I*sp.Integer(s)
    R=list(range(-D,D+1));cols=[]
    for r in R:cols.append([(int(r**k),0) for k in range(d)])
    for rr in S:
        col=[]
        for k in range(d):
            val=sp.expand(q**(D-k)*rr**k*base**k)
            col.append((int(sp.re(val)),int(sp.im(val))))
        cols.append(col)
    return R,cols

def hcoord_row(col):
    z=[sp.Integer(re)+sp.I*sp.Integer(im) for re,im in col];d=len(z)
    row=[int(sp.expand(w*sp.conjugate(w))) for w in z]
    for i in range(d):
        for j in range(i+1,d):
            p=sp.expand(z[i]*sp.conjugate(z[j]));row.extend([int(2*sp.re(p)),int(2*sp.im(p))])
    return row

def modular_row_rank(rows, prime=2147483647):
    """Exact full-row-rank certificate: a nonzero minor modulo prime."""
    A=[[int(x)%prime for x in row] for row in rows]
    m=len(A); n=len(A[0]) if m else 0; r=0; piv=[]
    for col in range(n):
        pivot=next((i for i in range(r,m) if A[i][col]),None)
        if pivot is None:continue
        A[r],A[pivot]=A[pivot],A[r]
        inv=pow(A[r][col],-1,prime)
        A[r]=[(v*inv)%prime for v in A[r]]
        for i in range(m):
            if i!=r and A[i][col]:
                q=A[i][col];A[i]=[(A[i][j]-q*A[r][j])%prime for j in range(n)]
        piv.append(col);r+=1
        if r==m:break
    return r,piv,prime

def sha(path):
    h=hashlib.sha256();h.update(path.read_bytes());return h.hexdigest()

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--d',type=int,required=True);ap.add_argument('--N',type=int,required=True);ap.add_argument('--omit',default=None);ap.add_argument('--out',type=Path,required=True);ap.add_argument('--rank',action='store_true')
    args=ap.parse_args()
    if args.d<4 or args.d%2:raise SystemExit('--d must be even and >=4')
    omit=tuple(map(int,(args.omit or ('2,3' if args.d==4 else '2,5')).split(',')))
    if len(set(omit))!=2:raise SystemExit('need two distinct omitted positive roots')
    args.out.mkdir(parents=True,exist_ok=True)
    variables,eqs,S,z=build_system(args.d,args.N,omit)
    stem=f'd{args.d}_N{args.N}_omit{omit[0]}_{omit[1]}'
    ms=args.out/(stem+'.ms');write_msolve(ms,variables,eqs)
    R,cols=frame_columns(args.d,args.N,S)
    frame=args.out/(stem+'_frame.json')
    frame.write_text(json.dumps({'status':'CANDIDATE_UNLESS_FINITE_N_CERTIFIED','d':args.d,'m':len(cols),'N':args.N,'zeta':{'re':[z[0],z[2]],'im':[z[1],z[2]]},'real_points':R,'rotated_s':S,'omit_positive':list(omit),'column_scaling':f'{z[2]}^{args.d-1}','columns':[[{'re':str(re),'im':str(im)} for re,im in col] for col in cols]},indent=2)+'\n')
    rank=None; rank_certificate=None
    if args.rank:
        rank,piv,prime=modular_row_rank([hcoord_row(c) for c in cols])
        rank_certificate={'prime':prime,'pivot_columns_zero_based':piv,'meaning':'nonzero row-rank minor modulo prime, hence exact over Q'}
    manifest={'theorem_status':'for every fixed even d, all sufficiently large N are proved PR','finite_N_status':'candidate pending exact real-root certificate','d':args.d,'m':4*args.d-5,'N':args.N,'omit_positive':list(omit),'zeta_num_den':list(z),'n_variables':len(variables),'n_equations':len(eqs),'equation_degrees':[p.total_degree() for p in eqs],'rank_R_LA':rank,'rank_certificate':rank_certificate,'files':{ms.name:sha(ms),frame.name:sha(frame)}}
    man=args.out/(stem+'_manifest.json');man.write_text(json.dumps(manifest,indent=2)+'\n')
    print(json.dumps(manifest,indent=2))
if __name__=='__main__':main()
