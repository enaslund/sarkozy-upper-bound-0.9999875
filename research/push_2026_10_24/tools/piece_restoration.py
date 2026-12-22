#!/usr/bin/env python3
"""Fresh piece-by-piece variance and mean restoration at the new exponent.

The selected reference and old marginal are unchanged. Upper prices are
chosen as in baseline.py; no historical scalar transport loss is needed.
All retained means use the unchanged, unpriced distinct-block exclusions.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from pathlib import Path
import json
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from prime_envelope import I,exp,ROOT
from baseline import compute as baseline,hi


def maximum(*values):
    values=[I(v)for v in values]
    return I(max(v.lo for v in values),max(v.hi for v in values))


def restore(C,h,M,chi):
    C,h,M,chi=map(I,(C,h,M,chi))
    ell=1-(C-1)*h
    assert ell.lo>0 and (C/2-ell).lo>0
    root=2*ell**2/(2*ell+C*chi+(chi*(4*ell*(C-ell)+C**2*chi)).sqrt())
    return maximum(0,ell/M,ell-C*chi.sqrt()/2,root)


@lru_cache(maxsize=1)
def inputs():
    old=baseline();r=ROOT/'research/roadmap_2026_10_18'
    def read(p):return json.loads(p.read_text())
    source=read(r/'item12/generated_c9800_b49_source.json')
    reserved=read(r/'coordinator/generated_c9800_b49_reserved_review.json')
    means=read(r/'coordinator/generated_c9800_b49_mean_review.json')
    extra=read(r/'coordinator/generated_c9800_b49_extra_pair_review.json')
    rows=[]
    for row,p,m,extra_row in zip(old['assigned_rows'],source['middle']['pieces'],means['bands'],extra['rows']):
        X=row['X'];assert X==p['X']==m['X']==extra_row['X']
        q,radius=F(1,X),F(1,isqrt(X));z=(1-q)*(1-2*q)
        rho=radius*(1+q)/(1-q);gamma=1+rho+q*(1+rho)/(1-2*q)
        eta=2*q*(1-q)/((1-3*q)*(1-4*q));den=1-(2/z+36)*q
        kf=((gamma*radius+(2/z+36)*q)/den+eta**2)/(1-eta)
        ke=F(3,X-3)
        loc=p['local'];eps=(hi(loc['rows']['2']['f'])+hi(loc['rows']['2']['h']))*radius
        starts=F(m['finite_start_sum_lower'])+max(F(m['analytic_coarse_lower']),F(m['analytic_global_lower']))
        rows.append({**{k:F(v)for k,v in row.items()if k!='X'},'X':X,
                     'kf':kf,'ke':ke,'eps':eps,'starts':starts,
                     'i2':hi(p['degree_charges'][0]),
                     'extra_ratio':F(extra_row['relative_added_coefficient'])})
    return F(reserved['selected_price_cap']),rows


@lru_cache(maxsize=64)
def compute(a):
    """Return lower-usable intervals; scaling t,rs,ra,kFF remains explicit."""
    a=F(a);assert F(441,625000)<=a<F('.001')
    t=exp(2*(a-F(441,625000))*F(78125,108))
    c0,rows=inputs();C=t*c0
    R=I('.000115298174')*t*exp((t-1)*(I('.70151833')+I('1.40293840')))
    qlf=qle=qff=qee=qssf=qsse=I(0)
    deltaf=deltapair=deltak=deltakk=I(0)
    minrest=I(1)
    for left in rows:
        l0=restore(C,left['h'],left['M'],left['chi'])
        gf=maximum(0,(l0/C-left['kf'])/(1-left['kf'])-R)
        ge=maximum(0,(l0/C-left['eps']-left['ke'])/(1-left['ke'])-R)
        assert gf.hi<1 and ge.hi<1
        qlf+=gf*left['sf'];qle+=ge*left['se']
        coupon=2*left['vD']*l0*left['starts']/((1+left['h'])*left['H'])
        deltaf+=coupon;deltak+=left['extra_ratio']*coupon
    for i,left in enumerate(rows):
        for j,right in enumerate(rows):
            h=(1+left['h'])*(1+right['h'])-1
            chi=(1+left['chi'])*(1+right['chi'])-1
            l0=restore(C**2,h,left['M']*right['M'],chi)
            minrest=I(min(minrest.lo,l0.lo),min(minrest.hi,l0.hi))
            kf=max(left['kf'],right['kf']);ke=max(left['ke'],right['ke'])
            eps=left['eps']+right['eps']+left['eps']*right['eps']
            gf=maximum(0,(l0/C**2-kf)/(1-kf)-R)
            ge=maximum(0,(l0/(2*C**2)-eps-ke)/(1-ke)-R)
            assert gf.hi<1 and ge.hi<1
            qff+=gf*left['f']*right['f']/4
            qee+=ge*left['e']*right['e']/2
            qssf+=gf*left['sf']*right['sf']/4
            qsse+=ge*left['se']*right['se']/2
            if j<i:continue
            starts=left['starts']*right['starts'] if i!=j else max(F(0),(left['starts']**2-left['i2']/left['X'])/2)
            coupon=2*left['vD']*right['vD']*l0*starts/((1+left['h'])*(1+right['h'])*left['H']*right['H'])
            deltapair+=coupon
            ti,tj=left['extra_ratio'],right['extra_ratio']
            deltakk+=(ti+tj+ti*tj)*coupon
    return dict(a=str(a),qLF=qlf.record(),qLE=qle.record(),qFF=qff.record(),qEE=qee.record(),
                qSSF=qssf.record(),qSSE=qsse.record(),deltaF=deltaf.record(),
                deltaPair=deltapair.record(),deltaK=deltak.record(),deltaKK=deltakk.record(),
                minimum_joint_restoration=minrest.record(),cap=C.record(),error=R.record())


def variance_and_mean(a,rs,ra,kff):
    row=compute(F(a));v={k:I(x['lo'],x['hi'])for k,x in row.items()if isinstance(x,dict)}
    t=exp(2*(F(a)-F(441,625000))*F(78125,108))
    variance=t*(I(rs)*v['qLF']+v['qLE'])+t**2*(I(rs)**2*v['qSSF']+v['qSSE']
             +I(kff)*I(ra)**2*v['qFF']+F(2,3)*v['qEE'])
    positive=2*v['deltaF']+2*v['deltaPair']+v['deltaK']+v['deltaKK']
    return variance,positive


if __name__=='__main__':
    old=compute(F(441,625000));new=compute(F('.000778'))
    assert F(old['qLF']['lo'])+F(old['qLE']['lo'])>F('.0386279944')
    for k,floor in [('qFF','.0037162190'),('qEE','.0039173831'),('deltaF','.1282816201'),
                    ('deltaPair','.0040786883'),('deltaK','.0105189140'),('deltaKK','.0006959773')]:
        assert F(old[k]['lo'])>F(floor),(k,old[k],floor)
    path=Path(__file__).resolve().parents[1]/'verification/piece_restoration.json'
    path.write_text(json.dumps(dict(status='PASS_PIECE_RESTORATION',baseline=old,probe=new),indent=2)+'\n')
    print('PASS_PIECE_RESTORATION',new['minimum_joint_restoration'])
