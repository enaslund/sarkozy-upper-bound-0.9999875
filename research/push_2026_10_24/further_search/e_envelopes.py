#!/usr/bin/env python3
"""Exact positive one-arm envelopes, improving the inherited E4 cost."""
from fractions import Fraction as F
from itertools import product,permutations
from pathlib import Path
import json
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'tools'))
from envelopes import sqrt_upper,GE


def matching_pairs():
    x=F('.707107')
    aligned={(0,0):x,(0,1):F(1),(1,0):F(1),(1,1):2*x}
    cross={(0,0):F(1),(0,1):x,(1,0):2*x,(1,1):F(1)}
    s0=(0,2,1);s1=(2,1,0);cycle=(1,2,0);inverse=(2,0,1)
    result={}
    for name,weights in (('aligned',aligned),('cross',cross)):
        for i,j in product(range(2),repeat=2):
            assert weights[i,j]*weights[1-i,1-j]>=1
        first={(i,j):F(0)for i,j in product(range(3),repeat=2)}
        full=dict(first)
        for (i,j),w in weights.items():
            first[i,j]+=w/2
            first[s0[i],(s0 if name=='aligned' else s1)[j]]+=w/2
            for sigma in permutations(range(3)):
                col=(sigma[j] if name=='aligned'
                     else cycle[sigma[inverse[j]]])
                full[sigma[i],col]+=w/6
        assert max(first.values())==x
        for (i,j),value in full.items():
            expected=(x if i==j else F(1,3)) if name=='aligned' else (
                x/3 if j==cycle[i] else (1+x)/3)
            assert value==expected
        mass=4*sum(weights.values(),F(0))
        assert mass==F('16.485284')<F('16.486')
        kh=GE**2*max(first.values());kb=GE**2*max(full.values())
        assert kh<F('.707108')
        assert kb<(F('.707108')if name=='aligned' else F('.569037'))
        result[name]=dict(kappa=str(kh),invariant_kappa=str(kb),mass=str(mass),
            first_reflection=[[str(first[i,j])for j in range(3)]for i in range(3)],
            full_background=[[str(full[i,j])for j in range(3)]for i in range(3)])
    return result


def even_matching(m,zeta='.0001585997'):
    assert m >= 2 and m%2 == 0
    x = sqrt_upper(F(1,2))
    vertices = list(product((0,1),repeat=m))
    weights = {v:(x if v == (0,)*m else 1/x if v == (1,)*m else F(1))
               for v in vertices}
    assert all(weights[v]*weights[tuple(1-t for t in v)]>=1 for v in vertices)
    reflected = {}
    coupling = {}
    for v,w in weights.items():
        for vv in (v,tuple(0 if t==0 else 2 for t in v)):
            reflected[vv] = reflected.get(vv,F(0))+w/2
        # C_i=P_i-J.  Every coefficient with a fixed J set has the same
        # sign, so collecting cannot increase or decrease its absolute sum.
        for mask in product((0,1),repeat=m):
            t=tuple(v[j] if mask[j] else 2 for j in range(m))
            coupling[t]=coupling.get(t,F(0))+w*(-1)**(m-sum(mask))
    maximum=max(reflected.values())
    mass=sum(map(abs,coupling.values()),F(0))
    assert maximum == x
    assert mass == 2**m*(2**m-2+x+1/x)
    return dict(m=m,x=str(x),weights={''.join(map(str,v)):str(w)for v,w in weights.items()},
                kappa=str(GE**m*maximum),mass=str(mass),
                remainder=str((1+F(zeta))**m-1))


if __name__=='__main__':
    result=dict(status='PASS_EXACT_EVEN_MATCHING_ENVELOPES',pairs=matching_pairs(),
                rows=[even_matching(m)for m in (2,4,6)])
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result['status'])
    for row in result['rows']:
        print(row['m'],float(F(row['kappa'])),float(F(row['mass'])))
