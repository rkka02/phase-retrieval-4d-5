from __future__ import annotations
import argparse,json,math,time,os
os.environ.setdefault('OMP_NUM_THREADS','5');os.environ.setdefault('OPENBLAS_NUM_THREADS','1');os.environ.setdefault('MKL_NUM_THREADS','1')
import numpy as np, torch
torch.set_default_dtype(torch.float64)
torch.set_num_threads(5)
PAIRS=[(i,j) for i in range(7) for j in range(i+1,7)]

def ortho(raw):
    u=raw[...,0];u=u/torch.linalg.vector_norm(u,dim=-1,keepdim=True).clamp_min(1e-14)
    v=raw[...,1]-(raw[...,1]*u).sum(-1,keepdim=True)*u
    v=v/torch.linalg.vector_norm(v,dim=-1,keepdim=True).clamp_min(1e-14)
    return torch.stack((u,v),-1)
def wedge(Q):return torch.stack([Q[...,i,0]*Q[...,j,1]-Q[...,j,0]*Q[...,i,1] for i,j in PAIRS],-1)
def eval_rows(x,logy):
    y=torch.exp(logy);w=torch.complex(x,y);pw=torch.stack([w**k for k in range(7)],-1);a=pw.real;b=pw.imag
    L=torch.stack([a[:,i]*b[:,j]-a[:,j]*b[:,i] for i,j in PAIRS],-1)
    return L/torch.linalg.vector_norm(L,dim=-1,keepdim=True).clamp_min(1e-20),y

def vals(L,P):return ((P@L.T)**2).sum(-1)

def inner(L,B=1024,steps=500,seed=0,keep=128):
    torch.manual_seed(seed);raw=torch.nn.Parameter(torch.randn(B,7,2));opt=torch.optim.Adam([raw],lr=.045)
    best=torch.full((B,),1e100);bestp=torch.zeros(B,21)
    for it in range(steps):
        opt.zero_grad(set_to_none=True);p=wedge(ortho(raw));v=vals(L.detach(),p);v.mean().backward();opt.step()
        with torch.no_grad():
            q=v<best;best[q]=v[q];bestp[q]=p[q]
        if it in (steps//2,3*steps//4):
            for g in opt.param_groups:g['lr']*=.35
    order=torch.argsort(best);out=[];ov=[]
    for ii in order.tolist():
        p=bestp[ii]
        if not out or max(abs(float(torch.dot(p,q))) for q in out)<.99995:
            out.append(p.clone());ov.append(float(best[ii]))
            if len(out)>=keep:break
    return torch.tensor(ov),torch.stack(out)

def outer(x,logy,bank,x0,y0,steps=400,lr=.01,radius=1.0,tau=.002):
    opt=torch.optim.Adam([x,logy],lr=lr)
    for it in range(steps):
        opt.zero_grad(set_to_none=True);L,y=eval_rows(x,logy);v=vals(L,bank)
        T=tau*(1.0-.8*it/max(1,steps-1));soft=-T*torch.logsumexp(-v/T,dim=0)
        # keep within a soft Euclidean tube around exact E seed
        dist=((x-x0)**2+(y-y0)**2)
        pen=.2*torch.relu(dist-radius*radius).pow(2).sum()+2e-5*dist.sum()
        # avoid collisions
        w=torch.complex(x,y);D=torch.abs(w[:,None]-w[None,:])+100*torch.eye(9)
        pen=pen+.02*torch.relu(.08-D).pow(2).sum()
        obj=soft-pen;(-obj).backward();torch.nn.utils.clip_grad_norm_([x,logy],20);opt.step()
    with torch.no_grad():L,y=eval_rows(x,logy);return L,y,vals(L,bank)

def run(seed=0,rounds=60,radius=1.0,out='/mnt/data/adversarial_F_near.json'):
    z=complex(-7,24)/25;S=(-5,-4,-3,-2,-1,1,3,4);W=np.array([z*s for s in S]+[4j])
    x0=torch.tensor(W.real);y0=torch.tensor(W.imag);x=torch.nn.Parameter(x0.clone());logy=torch.nn.Parameter(torch.log(y0.clone()))
    bank=wedge(ortho(torch.randn(2000,7,2)));hist=[];best=(0,None);t0=time.time()
    for rd in range(rounds):
        L,y=eval_rows(x,logy)
        iv,ip=inner(L,B=1536,steps=600,seed=seed*1000+rd,keep=128)
        oracle=float(iv.min());nroot=int((iv<1e-12).sum());
        # add diverse adversaries and keep hardest old points
        bank=torch.cat([bank,ip.detach()],0)
        with torch.no_grad():
            vv=vals(L,bank);hard=torch.argsort(vv)[:min(2500,len(bank))];rand=torch.randperm(len(bank))[:min(1000,len(bank))];bank=bank[torch.unique(torch.cat([hard,rand]))]
        L,y,bv=outer(x,logy,bank,x0,y0,steps=500 if rd<10 else 300,lr=.012 if rd<10 else .005,radius=radius,tau=.005 if rd<10 else .001)
        # fresh oracle after move
        cv,cp=inner(L,B=1024,steps=500,seed=999000+seed*1000+rd,keep=64)
        check=float(cv.min());
        rec={'round':rd,'before':oracle,'roots_before':nroot,'after':check,'finite_min':float(bv.min()),'bank':len(bank),'x':x.detach().tolist(),'y':y.detach().tolist(),'elapsed':time.time()-t0}
        hist.append(rec);print(json.dumps(rec),flush=True)
        if check>best[0]:best=(check,(x.detach().clone(),y.detach().clone()))
        if check>1e-7:
            sv,sp=inner(L,B=8192,steps=1600,seed=777000+rd,keep=256);strong=float(sv.min());print('STRONG',strong,int((sv<1e-12).sum()),flush=True);rec['strong']=strong
            if strong>1e-8:best=(strong,(x.detach().clone(),y.detach().clone()));break
        bank=torch.cat([bank,cp.detach()],0)
    bx,by=best[1] if best[1] else (x.detach(),y.detach())
    data={'seed':seed,'radius':radius,'best':best[0],'x':bx.tolist(),'y':by.tolist(),'history':hist}
    json.dump(data,open(out,'w'),indent=2);print('SAVED',out,'BEST',best[0],flush=True)
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--seed',type=int,default=0);ap.add_argument('--rounds',type=int,default=60);ap.add_argument('--radius',type=float,default=1.0);ap.add_argument('--out',default='/mnt/data/adversarial_F_near.json');a=ap.parse_args();run(a.seed,a.rounds,a.radius,a.out)
