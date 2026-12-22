#!/usr/bin/env python3
"""Exact39-score collection on all20 surviving single coincidences."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import argparse,json,random
from check_coherent39_accounting import selected

HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2]


def run():
    words=selected()
    pins=[(a,b)for a in(0,1,4,5)for b in(6,7,10,11)]
    pins += [(a,b)for a in(2,3)for b in(8,9)]
    rows=[];finite=0
    for a,b in pins:
        coefficients=defaultdict(F);holes=[]
        for support,c in words.items():
            s=set(support)
            if a in s and b in s:
                s.remove(a);s.remove(b);holes.append((tuple(sorted(s)),c))
            elif b in s:s.remove(b);s.add(a)
            coefficients[tuple(sorted(s))]+=c
        coefficients={s:c for s,c in coefficients.items()if c}
        assert min(map(len,coefficients))>=4
        leading=sum(abs(c)*(len(s)-2+len(s)%2)for s,c in coefficients.items())
        tail=sum(abs(c)for s,c in coefficients.items()if len(s)%2==0)
        tail+=sum(abs(c)for s,c in holes)
        price=(leading,tail)
        assert price in((F(64,5),F(8,5)),(F(10),F(11,5)),(F(26,3),F(31,15)))
        for p in(11,19,23):
            rng=random.Random(1000*p+20*a+b)
            for trial in range(3):
                labels=rng.sample(range(p),11);assigned={};i=0
                for v in range(12):
                    if v==b:continue
                    assigned[v]=labels[i];i+=1
                assigned[b]=assigned[a]
                def chi(x):
                    z=pow(x%p,(p-1)//2,p)
                    return 0 if not z else(1 if z==1 else-1)
                def psi(s,t):
                    value=1
                    for v in s:value*=chi(t-assigned[v])
                    return value
                original=sum(c*sum(psi(s,t)for t in range(p))for s,c in words.items())
                collapsed=sum(c*sum(psi(s,t)for t in range(p))for s,c in coefficients.items())
                corrected=collapsed-sum(c*psi(s,assigned[a])for s,c in holes)
                assert original==corrected,(p,a,b,trial)
                finite+=1
        rows.append(dict(pin=[a,b],leading=str(leading),r_tail=str(tail),
          collapsed_support_count=len(coefficients),
          degree_counts={str(k):v for k,v in Counter(map(len,coefficients)).items()},
          coefficients=[dict(support=list(s),coefficient=str(c))for s,c in sorted(coefficients.items())],
          hole_mass=str(sum(abs(c)for s,c in holes))))
    counts=Counter((v['leading'],v['r_tail'])for v in rows)
    assert counts=={('64/5','8/5'):8,('10','11/5'):6,('26/3','31/15'):6}
    bypin={tuple(v['pin']):(F(v['leading']),F(v['r_tail']))for v in rows}
    for a in(2,3):
        assert Counter(bypin[a,b]for b in(8,9))=={(F(10),F(11,5)):1,(F(26,3),F(31,15)):1}
    r=F(1,2**20);high=F(64,5)+F(8,5)*r
    assert high>=10+F(11,5)*r and high>=F(26,3)+F(31,15)*r
    assert high<14+r
    return dict(status='PASS_EXACT_COHERENT39_SINGLE_PIN_COLLECTION',
      pins=rows,type_counts={str(k):v for k,v in counts.items()},
      finite_identity_checks=finite,core_leading_weight=32,
      same_layer_private_weight=32,cross_layer_private_weight=32,
      scope='Exact one-pin polynomial identity and Weil coefficient collection; balanced extension histograms and Schur bounds are proved in the companion note.')


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--output',type=Path,required=True)
    args=ap.parse_args();result=run()
    paths=[Path(__file__),HERE/'check_coherent39_accounting.py',
      HERE/'check_coherent_rectangle_covariance.py',HERE/'COHERENT39_SINGLE_PIN_REFINEMENT.md',
      ROOT/'research/advance_2026_10_24/local/L20_COLLISION_BALANCED.md']
    result['source_sha256']={str(p.relative_to(ROOT)):sha256(p.read_bytes()).hexdigest()for p in paths}
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(result['status'],result['finite_identity_checks'])


if __name__=='__main__':main()
