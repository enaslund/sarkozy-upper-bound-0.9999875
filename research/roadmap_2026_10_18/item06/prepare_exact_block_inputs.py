#!/usr/bin/env python3
"""Authenticate rational upper logs and the fixed finite partition inputs."""
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import csv
import hashlib
import json

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
LOG_BITS=40
NAMES=[9500,9600,10000,10500,11000]


def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def log_bounds(n):
    k=n.bit_length()-1
    y=F(n,2**k)
    z=(y-1)/(y+1)
    def series(z):
        term=z;total=F(0)
        for j in range(40):
            total+=2*term/F(2*j+1)
            term*=z*z
        tail=2*term/F(81)/(1-z*z)
        return total,total+tail
    l2,h2=series(F(1,3));lo,hi=series(z)
    return k*l2+lo,k*h2+hi


def ceil_fraction(q):return -((-q.numerator)//q.denominator)


def quarter_endpoint(n):
    target=1<<n
    root=isqrt(isqrt(target))
    if root**4<target:root+=1
    return root+(root%2)


def main():
    origin=ROOT/'research/roadmap_2026_10_18/item14/prime_class_counts_independent.csv'
    first=2**24;stop=4800162890
    with origin.open() as f:
        bins=[{k:int(v) for k,v in row.items()} for row in csv.DictReader(f) if int(row['lo'])>=first]
    assert bins[0]['lo']==first and bins[-1]['hi']==stop
    path=HERE/'exact_block_bins.csv'
    with path.open('w') as f:
        w=csv.writer(f,lineterminator='\n');w.writerow(['lo','hi','class1','class3','log_upper_2pow40'])
        for j,row in enumerate(bins):
            lo,hi=log_bounds(row['hi'])
            upper=ceil_fraction(hi*(1<<LOG_BITS))
            assert F(upper,1<<LOG_BITS)>=hi and hi-lo<F(1,1<<100)
            w.writerow([row[k] for k in ['lo','hi','class1','class3']]+[upper])
            if j%1000==0:print('upper logarithms',j,len(bins),flush=True)
    cuts=sorted({first,stop}|{quarter_endpoint(n) for n in range(96,134) if first<=quarter_endpoint(n)<=stop})
    parts=HERE/'exact_block_parts.csv'
    with parts.open('w') as f:
        w=csv.writer(f,lineterminator='\n');w.writerow(['lo','hi']);w.writerows(zip(cuts,cuts[1:]))
    budgets=HERE/'exact_block_budgets.txt'
    records=[]
    with budgets.open('w') as f:
        for name in NAMES:
            c=F(name,10**9);a=72*c;L=1/(2*a)
            integer=(L.numerator*(1<<LOG_BITS))//L.denominator
            f.write(str(integer)+'\n')
            records.append(dict(c_star=str(c),a_star=str(a),budget=str(L),
                                budget_integer_2pow40=integer))
    out=dict(status='PASS_AUTHENTICATED_BLOCK_INPUTS',first=first,stop=stop,
        log_bits=LOG_BITS,weight_bits=95,price_bits=16,
        logarithm_proof='40-term positive atanh series after dyadic reduction; explicit geometric remainder; final upward rounding to2^-40.',
        mandatory_cuts=cuts,budgets=records,
        source_sha256={str(p.relative_to(ROOT)):sha(p) for p in [origin,Path(__file__),path,parts,budgets]})
    (HERE/'exact_block_inputs.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out['status'],len(bins),'bins',len(cuts)-1,'parts',flush=True)


if __name__=='__main__':main()
