#!/usr/bin/env python3
"""Exact physical dictionary and two-matching classification, no SDP."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations,product
from pathlib import Path
import argparse,json
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2]
VERTICES=tuple(product(range(6),range(2)));ID={v:i for i,v in enumerate(VERTICES)}


def dictionary():
    generators=[tuple(ID[((2*k-1-j)%6,b)]for j,b in VERTICES)for k in range(3)]
    group={tuple(range(12))}
    while True:
        nxt=group|{tuple(g[h[i]]for i in range(12))for g in group for h in generators}
        if nxt==group:break
        group=nxt
    assert len(group)==6
    left=tuple(ID[(j,b)]for j in(0,2)for b in range(2))
    right=tuple(ID[(j,b)]for j in(5,3)for b in range(2))
    sign={ID[(j,b)]:(-1 if j in(0,5) else 1)for j in(0,2,3,5)for b in range(2)}
    words=defaultdict(F)
    for kl,kr in product((3,4),repeat=2):
        for a,b in product(combinations(left,kl),combinations(right,kr)):
            support=tuple(a+b);coef=F(1,5)
            for v in support:coef*=sign[v]
            for g in group:words[tuple(sorted(g[v]for v in support))]+=coef/6
    words={s:c for s,c in words.items()if c};assert len(words)==75
    assert {abs(c)for c in words.values()}=={F(1,15)}
    return words,group


def parts(s,cut):
    left={ID[((cut+j)%6,b)]for j in range(3)for b in range(2)}
    coreleft={ID[((cut+j)%6,b)]for j in(0,2)for b in range(2)}
    privleft=left-coreleft
    reflection=lambda v:ID[((2*cut-1-VERTICES[v][0])%6,VERTICES[v][1])]
    a=set(s)&left;b={reflection(v)for v in set(s)-left}
    return a&coreleft,a&privleft,b&coreleft,b&privleft


def two_matching(a,b):return bool(a and b and len(a|b)>=2)


def good(a,b,cut):
    ac,ap,bc,bp=parts(a,cut);uc,up,vc,vp=parts(b,cut)
    return ((two_matching(ac,uc)and two_matching(bc,vc))or
            (two_matching(ap,up)and two_matching(bp,vp)))


def run():
    words,group=dictionary();keys=sorted(words)
    failed=[(a,b)for a,b in product(keys,repeat=2)if not good(a,b,0)]
    assert len(failed)==16 and all(a==b for a,b in failed)
    types=Counter((sum(map(len,parts(a,0)[:2])),sum(map(len,parts(a,0)[2:])))for a,b in failed)
    assert types==Counter({(2,4):8,(4,2):8})
    selected={s:c for s,c in words.items()if all(good(s,s,k)for k in range(6))}
    assert len(selected)==51
    for a,b in product(selected,repeat=2):
        assert all(good(a,b,k)for k in range(6))
    for g in group:
        assert {tuple(sorted(g[v]for v in s)):c for s,c in selected.items()}==selected
    variance=sum((c*c for c in selected.values()),F(0));assert variance==F(17,75)
    # Every accepted core/private support pair has an explicit two-output
    # matching; this checks the nested and equal-support cases separately.
    graph_cases=0
    for n in(2,4):
        subsets=[set(s)for k in range(1,n+1)for s in combinations(range(n),k)]
        for a,b in product(subsets,repeat=2):
            if not two_matching(a,b):continue
            kinds=[]
            for i,j in combinations(a|b,2):
                edges={(x,y)for x in(i,j)for y,S in enumerate((a,b))if x in S}
                if ((i,0)in edges and(j,1)in edges)or((i,1)in edges and(j,0)in edges):kinds.append(len(edges))
            assert kinds and min(kinds)in(2,3,4)
            assert min(kinds)==4 if a==b else min(kinds)in(2,3)
            graph_cases+=1
    return dict(status='PASS_EXACT_COHERENT_RECTANGLE_DICTIONARY',
        scope='Whole-rectangle off-auxiliary-diagonal criterion and exact physical support classification. No complete coherent-law or exponent claim.',
        physical_group_size=6,original_trace_count=75,original_ordered_pairs=5625,
        passed_pairs=5609,remaining_self_squares=[list(a)for a,b in failed],
        filtered_trace_count=51,filtered_ordered_pairs=2601,
        checked_chamber_pairs=6*2601,raw_product_graph_cases=graph_cases,
        formal_unweighted_variance=str(variance),
        coefficients=[dict(support=list(s),coefficient=str(c))for s,c in sorted(selected.items())])


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--output',type=Path,required=True);args=ap.parse_args()
    out=run();paths=[Path(__file__),HERE/'COHERENT_RECTANGLE_COVARIANCE.md']
    out['source_sha256']={str(p.relative_to(ROOT)):sha256(p.read_bytes()).hexdigest()for p in paths}
    args.output.write_text(json.dumps(out,indent=2)+'\n');print(out['status'],out['filtered_trace_count'],out['checked_chamber_pairs'])


if __name__=='__main__':main()
