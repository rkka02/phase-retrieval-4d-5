from __future__ import annotations
import os
os.environ.setdefault('OMP_NUM_THREADS','1');os.environ.setdefault('OPENBLAS_NUM_THREADS','1');os.environ.setdefault('MKL_NUM_THREADS','1')
import argparse,json,sys,time
from concurrent.futures import ProcessPoolExecutor,as_completed
from itertools import combinations

def worker(T):
    sys.path.insert(0,'/mnt/data')
    from oneline_e_exact import classify
    r=classify(tuple(T))
    return tuple(T),r.get('real_roots'),r.get('degree'),r.get('status'),r.get('gb_time')

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--N',type=int,default=7);ap.add_argument('-w',type=int,default=6);ap.add_argument('--out',default='');a=ap.parse_args()
    pool=tuple(range(-a.N,0))+tuple(range(1,a.N+1))
    subs=list(combinations(pool,8)); print('pool',pool,'8sets',len(subs),flush=True)
    good=set(); rows=[];t=time.time()
    with ProcessPoolExecutor(max_workers=a.w) as ex:
        fs=[ex.submit(worker,T) for T in subs]
        for k,f in enumerate(as_completed(fs),1):
            T,rr,d,st,gt=f.result(); rows.append((T,rr,d,st,gt))
            if rr==0:good.add(T)
            if k%100==0:print('done',k,'good',len(good),'elapsed',round(time.time()-t,1),flush=True)
    found=[]
    for S in combinations(pool,9):
        if all(tuple(S[:i]+S[i+1:]) in good for i in range(9)):
            found.append(S); print('FOUND',S,flush=True)
    out=a.out or f'/mnt/data/oneline_pool_N{a.N}.json'
    json.dump({'pool':pool,'good8':[list(T) for T in sorted(good)],'found9':[list(S) for S in found],
               'counts':{'all8':len(subs),'good8':len(good),'all9':len(list(combinations(pool,9))),'found9':len(found)}},open(out,'w'),indent=2)
    print('summary good',len(good),'found',len(found),'elapsed',round(time.time()-t,1),'out',out)
if __name__=='__main__':main()
