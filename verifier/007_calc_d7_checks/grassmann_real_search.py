from __future__ import annotations
import itertools, numpy as np
from scipy.optimize import least_squares

def pairs(n):return [(i,j) for i in range(n) for j in range(i+1,n)]
def ell_matrix(W,n):
 L=np.array([[(w**r*np.conj(w)**s).imag for r,s in pairs(n)] for w in W],float)
 L/=np.linalg.norm(L,axis=1)[:,None]
 return L

def chart_p(L,n,piv=(0,1),x=None):
 # Rows u,v, pivot columns identity. x shape 2*(n-2)
 others=[j for j in range(n) if j not in piv]
 X=np.zeros((2,n));X[0,piv[0]]=1;X[1,piv[1]]=1
 if x is not None:
  X[:,others]=np.array(x).reshape(2,len(others))
 u,v=X
 p=np.array([u[i]*v[j]-u[j]*v[i] for i,j in pairs(n)])
 return p

def residual(x,L,n,piv):return L@chart_p(L,n,piv,x)
def find_real(W,n,starts=20,seed=0,max_nfev=2000,tol=1e-10):
 L=ell_matrix(W,n); rng=np.random.default_rng(seed)
 best=(1e99,None,None)
 pivs=list(itertools.combinations(range(n),2))
 for pp,piv in enumerate(pivs):
  # scales starts
  for s in range(starts):
   scale=[0.05,0.2,1,3,10][s%5]
   x=rng.normal(scale=scale,size=2*(n-2))
   res=least_squares(residual,x,args=(L,n,piv),method='trf',ftol=1e-13,xtol=1e-13,gtol=1e-13,max_nfev=max_nfev)
   norm=np.linalg.norm(res.fun)
   if norm<best[0]:best=(norm,piv,res.x)
   if norm<tol:return best
 return best

if __name__=='__main__':
 z1=complex(-7,24)/25;z2=complex(-13,84)/85;S=[-6,-5,-4,-3,-2,-1,1,3,4]
 W10=[z1*s for s in S]+[z2*2]
 for drop in range(10):
  W=W10[:drop]+W10[drop+1:]
  b=find_real(W,7,starts=3,seed=drop,max_nfev=1000)
  print(drop,b[0],b[1])
