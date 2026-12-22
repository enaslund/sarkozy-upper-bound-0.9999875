#!/usr/bin/env python3
"""Authenticate inherited scalar bounds and reconstruct CHOSEN upper prices.

An upper price is not a lower bound for the actual norm. The exact sums
here become assigned prices through record-expansion(iii); see TRANSPORT.md.
"""
from fractions import Fraction as F
from pathlib import Path
from math import isqrt
import hashlib
import importlib.util
import json
import sys
HERE=Path(__file__).resolve().parents[1]
ROOT=HERE.parents[1]
R=ROOT/'research/roadmap_2026_10_18'
SCALE=10**30


def up(x):
    x=F(x)
    return F(-((-x*SCALE).__floor__()),SCALE)


def hi(x):
    return up(x['hi'])


def compute():
    used=[]
    def read(path):
        used.append(path)
        return json.loads(path.read_text())
    source_path=R/'item12/generated_c9800_b49_source.json'
    source=read(source_path)
    source_hash=hashlib.sha256(source_path.read_bytes()).hexdigest()
    data={k:read(R/f'coordinator/generated_c9800_b49_{k}_review.json')
          for k in ('reserved','direct','mean','pair','extra_pair')}
    base=data['reserved'];mid=source['middle']
    assert source_hash==base['source_candidate_sha256']
    assert all(d.get('source_sha256',d.get('source_candidate_sha256'))==source_hash
               for d in data.values())
    uppers={'U':(mid['U0']['hi'],'.70151833'),
            'P':(mid['positive']['hi'],'.70147625'),
            'V':(mid['variation']['hi'],'1.40293840'),
            'B':(base['B_upper'],'2.016927868755108'),
            'R':(base['Rerr_upper'],'.000115298174'),
            'L':(base['costs_upper']['first'],'.000115294'),
            'Sm':(mid['S']['hi'],'.10779241'),
            'Am':(mid['A']['hi'],'.69161723'),
            'S':(source['S']['hi'],'.123347551506697'),
            'A':(source['A']['hi'],'.700775921288599'),
            'TK':(data['extra_pair']['selected_extra_price_upper'],'.0287742815')}
    lowers={'qL':(base['variance_saving_lower_for_upper_majorant'],'.0386279944'),
            'qF':(base['joint_F_skew_saving_lower_for_upper_majorant'],'.0037162190'),
            'qE':(base['joint_E_skew_saving_lower_for_upper_majorant'],'.0039173831'),
            'qss':(base['joint_symmetric_saving_lower_for_upper_majorant'],'.0003695070'),
            'deltaF':(data['mean']['delta_F_lower'],'.1282816201'),
            'deltaPair':(data['pair']['delta_pair_lower'],'.0040786883'),
            'deltaK':(data['extra_pair']['extra_singleton_mean_lower'],'.0105189140'),
            'deltaKK':(data['extra_pair']['extra_pair_mean_lower'],'.0006959773')}
    assert all(F(v)<=F(cap)for v,cap in uppers.values())
    assert all(F(v)>=F(floor)for v,floor in lowers.values())
    # Identical directed rounding to the authenticated baseline replay.
    totals={k:F(0)for k in ('f','e','sf','se','other_a','other_s')}
    rows=[]
    for p,b,d in zip(mid['pieces'],base['rows'],data['direct']['rows']):
        X=p['X'];assert X==b['X']==d['X']
        local=p['local'];w={k:F(v)for k,v in local['weights'].items()}
        i2,i3,i4=map(hi,p['degree_charges'])
        values=dict(f=2*up(w['D']*hi(local['F']['skew_coefficient'])*i2),
                    e=2*up(w['S']*hi(local['E']['skew_coefficient'])*i2),
                    sf=up(2*w['D']*hi(local['F']['symmetric_coefficient'])*i2),
                    se=up(2*w['S']*hi(local['E']['symmetric_coefficient'])*i2),
                    other_a=up(hi(local['A3'])*i3),
                    other_s=up(hi(local['S3'])*i3+hi(local['S4'])*i4))
        assert values['sf']==F(b['F_price_upper'])
        assert values['se']==F(b['E_price_upper'])
        for k,v in values.items():totals[k]+=v
        r=F(1,isqrt(X))
        h=(3*w['D']+2*w['S']+w['vL'])*r+(6*w['R']+3*w['vD']+2*w['vS'])*r*r
        h+=(2*w['C']+6*w['vR'])*r**3+2*w['vC']*r**4
        rows.append(dict(X=X,**{k:str(v)for k,v in values.items()},h=str(h),
                         M=b['M_upper'],chi=str(up(F(b['root_half_full_variation_upper'])**2)),
                         H=d['physical_density_upper'],vD=str(w['vD'])))
    assert totals['f']==F(base['joint_F_eligible_skew_price_upper'])
    assert totals['e']==F(base['joint_E_eligible_skew_price_upper'])
    assert totals['f']+totals['e']+totals['other_a']<F('.69161723')
    assert totals['sf']+totals['se']+totals['other_s']<F('.10779241')
    # Independent old-restoration endpoint audit. Its inputs are stored
    # upper bounds from the fully reproduced October 18 checkpoint.
    script=R/'coordinator/replay_exact_restoration_review.py';used.append(script)
    spec=importlib.util.spec_from_file_location('old_restoration',script)
    restore=importlib.util.module_from_spec(spec);spec.loader.exec_module(restore)
    C=F(base['selected_price_cap']);assert C>F('2.7755')
    joint=[]
    for left in rows:
        for right in rows:
            h=(1+F(left['h']))*(1+F(right['h']))-1
            chi=(1+F(left['chi']))*(1+F(right['chi']))-1
            ell=1-(C*C-1)*h
            joint.append(restore.bounded_restore(ell,C*C,chi,F(left['M'])*F(right['M'])))
    assert min(joint)>F('.907445')
    hstar=F('.092555')/(2*(F('2.7755')**2-1))
    assert all(F(row['h'])<hstar for row in rows)
    q,r=F(1,39903170),F(1,6316)
    z=(1-q)*(1-2*q);eta=2*q*(1-q)/((1-3*q)*(1-4*q))
    rho=r*(1+q)/(1-q);gamma=1+rho+q*(1+rho)/(1-2*q)
    kap=((gamma*r+(2/z+36)*q)/(1-(2/z+36)*q)+eta**2)/(1-eta)
    assert 6316**2<39903170 and kap<F('.000159306')
    used += [Path(__file__).resolve(),ROOT/'paper/sections/record_2026_10_18/variance_linear.tex',
             ROOT/'paper/sections/record_2026_10_18/positive_means.tex']
    return dict(status='PASS_AUTHENTICATED_BASELINE',
                upper_slacks={k:str(F(c)-F(v))for k,(v,c)in uppers.items()},
                lower_slacks={k:str(F(v)-F(c))for k,(v,c)in lowers.items()},
                assigned_totals={k:str(v)for k,v in totals.items()},assigned_rows=rows,
                joint_restoration_lower=str(min(joint)),h_upper=str(hstar),centered_norm_upper=str(kap),
                source_sha256={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest()for p in used},
                scope='Assigned upper prices in a positive complete polynomial; not lower bounds for actual costs.')


if __name__=='__main__':
    result=compute()
    (HERE/'verification/baseline.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result['status'],result['assigned_totals'])
