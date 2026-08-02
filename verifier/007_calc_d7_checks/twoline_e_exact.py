from __future__ import annotations
import math,time
from functools import lru_cache
import sympy as sp

a3,a4,a5,a6,b3,b4,b5,b6,tau=sp.symbols('a3 a4 a5 a6 b3 b4 b5 b6 tau')
U=[sp.Integer(1),0,a3,a4,a5,a6]; V=[0,sp.Integer(1),b3,b4,b5,b6]
PAIRS=[(i,j) for i in range(6) for j in range(i+1,6)]
def p(i,j):return sp.expand(U[i]*V[j]-U[j]*V[i])
def ell(re,im,den):
    w=sp.Rational(re,den)+sp.I*sp.Rational(im,den)
    return sp.expand(sum(sp.im(sp.expand(w**i*sp.conjugate(w)**j))*p(i,j) for i,j in PAIRS))
def dcoeff(re=-7,im=24,den=25):
    z=sp.Rational(re,den)+sp.I*sp.Rational(im,den)
    ss={k:sp.im(sp.expand(z**k)) for k in range(1,6)}
    d={m:sp.Integer(0) for m in range(1,10)}
    for i,j in PAIRS:d[i+j]+=ss[j-i]*p(i,j)
    return {m:sp.expand(v) for m,v in d.items()}
D=dcoeff(); t=sp.symbols('t')
def hcoeff(T):
    h=sp.Poly(sp.prod(t-s for s in T),t,domain=sp.QQ)
    return [h.nth(k) for k in range(8)]
def intpoly(q):return sp.expand(sp.together(q).as_numer_denom()[0])
def variations(ss):return sum(ss[i]!=ss[i-1] for i in range(1,len(ss)))
def sturm(P):
    x=P.gens[0];seq=sp.sturm(P.as_expr(),x)
    def sg(f,plus):
      q=sp.Poly(f,x,domain=sp.QQ); s=1 if q.LC()>0 else -1
      return s if plus else s*((-1)**q.degree())
    sm=[sg(f,False) for f in seq];sp_=[sg(f,True) for f in seq]
    return variations(sm)-variations(sp_),sm,sp_,[sp.degree(f,x) for f in seq]
def primints(P):
    cs=P.all_coeffs();den=sp.ilcm(*[sp.denom(c) for c in cs]);vs=[int(c*den) for c in cs];g=0
    for v in vs:g=math.gcd(g,abs(v))
    if g:vs=[v//g for v in vs]
    if vs[0]<0:vs=[-v for v in vs]
    return vs

@lru_cache(None)
def classify(T_tuple, eta_re,eta_im,eta_den=1, certificate=False):
    T=tuple(sorted(T_tuple));hc=hcoeff(T);d1=D[1]
    # Dline(t)=t*h(t)*(c0+c1*t), c0=d1/h0; tau=c1.
    eq=[sp.expand(hc[0]*D[m]-d1*(hc[m-1] if 0<=m-1<len(hc) else 0)-tau*hc[0]*(hc[m-2] if 0<=m-2<len(hc) else 0)) for m in range(2,10)]
    sol=sp.solve(eq[:3],(b3,a3,a4),dict=True,simplify=False,rational=True)
    if len(sol)!=1:return {'status':'linear_solve_failed','n':len(sol),'T':T}
    rem=[intpoly(e.subs(sol[0])) for e in eq[3:]]
    off=intpoly(ell(eta_re,eta_im,eta_den).subs(sol[0]))
    polys=rem+[off]
    order=(a5,a6,b4,b6,tau,b5)
    t0=time.time();G=sp.groebner(polys,*order,order='grevlex',method='f5b');tg=time.time()-t0
    if not G.is_zero_dimensional:return {'status':'positive_dimensional','T':T,'gb_time':tg,'basis':len(G.polys)}
    t1=time.time();H=G.fglm(order='lex');tf=time.time()-t1
    unis=[]
    for q in H.polys:
      fs=q.as_expr().free_symbols
      if len(fs)==1:
       x=next(iter(fs));unis.append(sp.Poly(q.as_expr(),x,domain=sp.QQ))
    if not unis:return {'status':'no_univariate','T':T,'gb_time':tg,'fglm_time':tf,'basis':len(H.polys)}
    P=max(unis,key=lambda q:q.degree());x=P.gens[0];P=sp.Poly(sp.primitive(P.as_expr(),x)[1],x,domain=sp.QQ)
    cnt,sm,sp_,degs=sturm(P)
    out={'status':'ok','T':T,'eta':[eta_re,eta_im,eta_den],'degree':P.degree(),'real_roots_chart':cnt,
         'squarefree':sp.gcd(P,P.diff()).degree()==0,'variable':str(x),'gb_time':tg,'fglm_time':tf,
         'var_minus':variations(sm),'var_plus':variations(sp_),'sturm_degrees':degs,'basis_len':len(H.polys)}
    if certificate:
      out.update(coeffs=primints(P),sign_minus=sm,sign_plus=sp_,linear_solution={str(k):str(v) for k,v in sol[0].items()},reduced_equations=[str(q) for q in polys])
    return out

if __name__=='__main__':
    S=(-5,-4,-3,-2,-1,1,3,4); eta=(-26,168,85)
    for j,s in enumerate(S):
      T=S[:j]+S[j+1:];z=time.time();r=classify(T,*eta);print('del',s,r['status'],r.get('degree'),r.get('real_roots_chart'),'times',round(r.get('gb_time',0),3),round(r.get('fglm_time',0),3),'tot',round(time.time()-z,3),flush=True)
