from __future__ import annotations
import itertools, math, time
from functools import lru_cache
import sympy as sp

# chart p12=1 for Gr(2,6)
a3,a4,a5,a6,b3,b4,b5,b6=sp.symbols('a3 a4 a5 a6 b3 b4 b5 b6')
VARS=(a3,a4,a5,a6,b3,b4,b5,b6)
U=[sp.Integer(1),sp.Integer(0),a3,a4,a5,a6]
V=[sp.Integer(0),sp.Integer(1),b3,b4,b5,b6]

def p(i,j): # zero based i<j
    return sp.expand(U[i]*V[j]-U[j]*V[i])

def rational_sines(re:int,im:int,den:int,nmax=5):
    z=sp.Rational(re,den)+sp.I*sp.Rational(im,den)
    out={}
    for k in range(1,nmax+1):
        zk=sp.expand(z**k)
        out[k]=sp.im(zk)
    return out

def d_coeffs(re=-7,im=24,den=25,n=6):
    ss=rational_sines(re,im,den,n-1)
    d={m:sp.Integer(0) for m in range(1,2*n-2)} # 1..9
    for i in range(n):
        for j in range(i+1,n):
            m=i+j
            if m>=1:
                d[m]+=ss[j-i]*p(i,j)
    return {m:sp.expand(v) for m,v in d.items()}

DCOEFF=d_coeffs()

def poly_coeffs_roots(S):
    t=sp.symbols('t')
    g=sp.Poly(sp.prod(t-sp.Integer(s) for s in S),t,domain=sp.QQ)
    return [g.nth(k) for k in range(9)] # k=0..8

def primitive_integer_coeffs(P:sp.Poly):
    coeffs=P.all_coeffs()
    den=sp.ilcm(*[sp.denom(c) for c in coeffs])
    vals=[int(c*den) for c in coeffs]
    g=0
    for v in vals:
        g=math.gcd(g,abs(v))
    if g:
        vals=[v//g for v in vals]
    if vals and vals[0]<0:
        vals=[-v for v in vals]
    return vals

def sturm_real_count(P:sp.Poly):
    x=P.gens[0]
    seq=sp.sturm(P.as_expr(),x)
    def sign_inf(f,plus):
        q=sp.Poly(f,x,domain=sp.QQ)
        lc=sp.sign(q.LC())
        if plus:return int(lc)
        return int(lc)*((-1)**q.degree())
    def variations(signs):
        z=[s for s in signs if s]
        return sum(z[i]!=z[i-1] for i in range(1,len(z)))
    vm=variations([sign_inf(f,False) for f in seq])
    vp=variations([sign_inf(f,True) for f in seq])
    return vm-vp, [sp.degree(f,x) for f in seq], vm, vp

@lru_cache(maxsize=None)
def classify(S_tuple, re=-7,im=24,den=25, verbose=False):
    S=tuple(sorted(S_tuple))
    if len(S)!=8 or 0 in S or len(set(S))<8: raise ValueError(S)
    dc=d_coeffs(re,im,den)
    gc=poly_coeffs_roots(S)
    d1=dc[1] # sin theta, since p12=1
    eq=[sp.expand(gc[0]*dc[m]-d1*gc[m-1]) for m in range(2,10)]
    # Use lex directly: this family is tiny and gives triangular basis rapidly.
    # Put b5 last so a univariate eliminant usually appears there.
    order=(a3,a4,a5,a6,b3,b4,b6,b5)
    t0=time.time()
    G=sp.groebner(eq,*order,order='grevlex',method='f5b')
    if not G.is_zero_dimensional:
        return {'S':S,'status':'positive_dimensional','gb_time':time.time()-t0}
    H=G.fglm(order='lex')
    unis=[]
    for q in H.polys:
        ex=q.as_expr();fs=ex.free_symbols
        if len(fs)==1:
            x=next(iter(fs));unis.append((sp.degree(ex,x),x,sp.Poly(ex,x,domain=sp.QQ)))
    if not unis:
        return {'S':S,'status':'no_univariate','gb_time':time.time()-t0,'basis_len':len(H.polys)}
    deg,x,P=max(unis,key=lambda z:z[0])
    P=sp.Poly(sp.primitive(P.as_expr(),x)[1],x,domain=sp.QQ)
    cnt,degs,vm,vp=sturm_real_count(P)
    out={'S':S,'status':'ok','degree':P.degree(),'real_roots':cnt,'squarefree':sp.gcd(P,P.diff()).degree()==0,
         'variable':str(x),'gb_time':time.time()-t0,'sturm_degrees':degs,'var_minus':vm,'var_plus':vp,
         'coeffs':primitive_integer_coeffs(P)}
    if verbose: print(out)
    return out

if __name__=='__main__':
    tests=[(-5,-4,-3,-2,-1,1,3,4),(-6,-5,-4,-3,-2,-1,1,3),(-6,-5,-4,-3,-2,-1,1,4),(-6,-5,-4,-3,-2,-1,3,4),(-6,-5,-4,-3,-2,1,3,4)]
    for S in tests:
        t=time.time();r=classify(tuple(S));print(S,r['status'],r.get('degree'),r.get('real_roots'),'time',time.time()-t,'gb',r.get('gb_time'))
