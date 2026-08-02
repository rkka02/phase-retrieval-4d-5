#!/usr/bin/env python3
"""Exact integer audit of all counting steps in the deficit-2 squaring lift."""
from __future__ import annotations
import argparse, json
from pathlib import Path


def catalan(n: int) -> int:
    import math
    return math.comb(2*n, n)//(n+1)


def power2(n: int) -> bool:
    return n>0 and (n & (n-1))==0


def audit(max_D: int) -> dict:
    failures=[]
    full_cases=0
    edge_cases=0
    parity=[]
    for D in range(4,max_D+1):
        M=2*D-5
        # Higher full layer: f+2q <= 2D-2, r<=floor(f/2)
        for f in range(0,2*D-1):
            for q in range(1,D):
                if f+2*q>2*D-2: continue
                for r in range(f//2+1):
                    full_cases+=1
                    if r+q>D-1:
                        failures.append(('full_budget',D,f,q,r))
                    remain=M-r
                    if q<=D-3 and remain<D+q-4:
                        failures.append(('full_low',D,f,q,r,remain,D+q-4))
                    if q==D-2 and remain<M-1:
                        failures.append(('full_edge',D,f,q,r,remain,M-1))
                    if q==D-1 and not (f==0 and r==0 and remain==M):
                        failures.append(('full_top',D,f,q,r,remain))
        # Higher edge layer: f+2q <= 2D-3
        for deleted_kind in ('imag','sqrt'):
            available=M if deleted_kind=='imag' else M-1
            for f in range(0,2*D-2):
                for q in range(1,D-1):
                    if f+2*q>2*D-3: continue
                    for r in range(f//2+1):
                        edge_cases+=1
                        if r+q>D-2:
                            failures.append(('edge_budget',deleted_kind,D,f,q,r))
                        remain=available-r
                        if q<=D-3 and remain<D+q-4:
                            failures.append(('edge_low',deleted_kind,D,f,q,r,remain,D+q-4))
                        if q==D-2:
                            if r!=0:
                                failures.append(('edge_qmax_r',deleted_kind,D,f,q,r))
                            needed=M-1
                            if deleted_kind=='imag':
                                if remain<needed:
                                    failures.append(('edge_imag_top',D,f,q,r,remain,needed))
                            else:
                                if remain!=needed:
                                    failures.append(('edge_sqrt_top',D,f,q,r,remain,needed))
        c=catalan(D-3)
        parity.append({'D':D,'Catalan_D_minus_3':c,'even':c%2==0,'predicted_allowed':not power2(D-2),'pass':(c%2==0)==(not power2(D-2))})
    return {
        'max_D':max_D,
        'full_integer_cases':full_cases,
        'edge_integer_cases':edge_cases,
        'failures':failures,
        'parity_audit':parity,
        'all_assertions_passed':not failures and all(x['pass'] for x in parity),
    }


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--max-D',type=int,default=100);ap.add_argument('--out',type=Path,default=Path(__file__).with_name('deficit2_audit_report.json'));args=ap.parse_args()
    r=audit(args.max_D);args.out.write_text(json.dumps(r,indent=2)+'\n')
    print(json.dumps({'out':str(args.out),'all_assertions_passed':r['all_assertions_passed'],'full_cases':r['full_integer_cases'],'edge_cases':r['edge_integer_cases']},indent=2))
    if not r['all_assertions_passed']: raise SystemExit(1)
if __name__=='__main__':main()
