#!/usr/bin/env python3
"""Cross-weighted extraction on the actual retained upper-root histograms.

Only the common completion factor changes. Every scalar star, collision,
frame, positive spectral bound and histogram signature is retained. Scale
the complete positive reference, then check all105 completion inequalities.
"""
from fractions import Fraction as F
from pathlib import Path
from math import ceil
from copy import deepcopy
import argparse,hashlib,json,sys
sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'certificates/root_caps'))
from interval import Iv as I
FIELD = dict(zip('LDSRC', 'LFEEE'))


def to_jsonable(x):
    if isinstance(x, I):
        return x.json()
    if isinstance(x, F) or (isinstance(x, int) and abs(x) >= 2**53):
        return str(x)
    if isinstance(x, dict):
        return {str(k): to_jsonable(v) for k, v in x.items()}
    if isinstance(x, (list, tuple)):
        return [to_jsonable(v) for v in x]
    return x


SOURCE=ROOT/'research/four_routes_2026_10_26/folded_states/upper_neumann_refined.json'
ROOTS=ROOT/'research/continuation_2026_10_24/upper_arithmetic/fractional_roots.json'


def divisor(name,p):
    r=1/I.of(p).sqrt()
    def rho(t):
        e=I.of(F(36,p))if t==0 else ((t-3)*2**(t-1)+2)*r+F(2**(t-1)-1+36*2**t,p)
        assert e.lt(1)
        return (1+e)/(1-e)
    return rho(8)**23*rho(10)**32/rho(0)**17 if name=='LL20'else rho(10)**54/rho(0)**16


def scale_row(row,h,d,cap):
    out=deepcopy(row)
    out['inputs']['L']['d']=str(d)
    for field in ('reserved_caps','reserved_state_caps'):out[field]['LL']=str(cap)
    for state,w in out['weights'].items():out['weights'][state]=str(F(w)*(1 if state=='LL'else h))
    for state,w in out['reserved_weights'].items():out['reserved_weights'][state]=str(F(w)*h)
    for polynomial in out['comparison'].values():
        for degree,value in polynomial.items():polynomial[degree]=str(h*F(value))
    return out


def gates(row):
    count=0
    for wkey,ikey in [('weights','inputs'),('reserved_weights','reserved_inputs')]:
        w={k:F(v)for k,v in row[wkey].items()}
        for axis in (0,1):
            for other in 'LDSRC':
                p={k:F(v)for k,v in row[ikey][FIELD[other]].items()}
                l,d,s,r,c=[w[t+other if axis==0 else other+t]for t in 'LDSRC']
                assert d>=p['d']*l and s>=p['M']*d and r>=p['f']*d+p['h']*s and c*s>=r*r
                count+=4
    for state,w in row['weights'].items():
        assert F(row['reserved_weights'][state])>=F(w)*F(row['reserved_state_caps'][state]);count+=1
    assert count==105
    return count


def run():
    source=json.loads(SOURCE.read_text());roots={int(z['p']):z['root']for z in json.loads(ROOTS.read_text())['rows']}
    out=[];updated=[]
    for row in source['rows']:
        p=int(row['X']);r=1/I.of(p).sqrt();evidence={}
        h=F(1);d=F(row['inputs']['L']['d']);cap=F(row['reserved_state_caps']['LL'])
        if p<2**52:
            oldroots=row.get('roots',roots.get(p));assert oldroots is not None
            for name,ev in row['even_root_evidence'].items():
                old=oldroots[name];iv=lambda v:I.of(F(v['hi']))
                div=divisor(name,p);assert div.lo>1
                N=iv(ev['nonstar'])/div
                eps=iv(old['zstar'])+N+iv(old['collision']);assert eps.lt(1)
                newg=(F(old['gstar'])+(N+iv(old['collision'])+iv(old['rank_one'])+iv(old['soft']))/r)/(1-eps)
                # Retain the previous positive cap and its entire block
                # inflation. The old rounded block coefficient is an upper
                # bound for old_g times that very same inflation.
                bound=newg/F(ev['g'])*F(ev['d'])
                newd=F(ceil(F(bound.hi)*10**6),10**6)
                evidence[name]=dict(divisor=div,nonstar=N,eps=eps,g=newg,block=bound,d=newd)
            triald=max(evidence['LL20']['d'],F(row['reserved_inputs']['L']['d']))
            trialcap=evidence['LL22']['d']
            trialh=max(triald/F(row['weights']['LD']),triald/F(row['weights']['DL']),trialcap/F(row['reserved_weights']['LL']))
            trialh=F(ceil(trialh*10**12),10**12)
            if trialh<1:h,d,cap=trialh,triald,trialcap
        changed=scale_row(row,h,d,cap);gates(changed);updated.append(changed)
        out.append(dict(X=p,Y=int(row['Y']),h=h,d=d,cap=cap,roots=evidence,gates=105))
    # Every comparison record scales by h: LL is accepted, and every other
    # ordinary record and every reserved record has its coefficient scaled.
    geometry=json.loads((ROOT/'research/advance_2026_10_24/upper/six_query_geometry.json').read_text())['rows']
    assert all(z['accepted']for z in geometry if z['layers']==2 and z['state']=='LL')
    sys.path.insert(0,str(ROOT/'research/four_routes_2026_10_26/coordinator_review'))
    import upper_normalization
    normal=upper_normalization.factors(dict(rows=updated))
    for row,norm in zip(out,normal):row['normalizer']=norm
    files=[Path(__file__),SOURCE,ROOTS]
    return to_jsonable(dict(status='PASS_AUTHOR_CROSS_WEIGHTED_ROOTS',rows=out,
        changed=sum(r['h']<1 for r in out),source_sha256={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest()for p in files}))


if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--output',type=Path,required=True);args=parser.parse_args()
    data=run();args.output.write_text(json.dumps(data,indent=2)+'\n')
    print(data['status'],'changed',data['changed'],'first factor',data['rows'][0]['h'])
