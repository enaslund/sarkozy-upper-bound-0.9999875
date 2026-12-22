#!/usr/bin/env python3
"""Independent scalar assembly for the beta reference and signed F law.

This does not import Candidate, its evaluator, its restoration class, or
any of its coupon assemblers. Primitive local prices, authenticated piece
inputs, exact prime moments, and finite envelope proofs remain explicit
shared premises. All combinatorics and the final scalar are rebuilt here.
"""
from collections import Counter
from copy import deepcopy
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement
from math import comb,factorial,prod
from pathlib import Path
import argparse
import hashlib
import json
import sys
sys.dont_write_bytecode=True
if not __debug__:raise SystemExit('Assertions must be enabled; do not use -O.')
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
AREA=HERE.parent
FROZEN=ROOT/'research/continuation_2026_10_24'
sys.path[:0]=[str(AREA/'global'),str(AREA/'local'),str(AREA/'envelopes'),
             str(FROZEN/'global'),str(FROZEN/'local'),str(FROZEN/'envelopes'),
             str(ROOT/'research/push_2026_10_24/tools')]
from prime_envelope import I,exp
from piece_data_beta import compute as piece_inputs,direct,up
from signed_sharp import raw_ledgers
from index_moments import moment,table_path
from envelope_domain import envelope_table
from build_signed_table import recertify_table
from invariant_error_mass import certify as invariant_coupling_mass


def serial(x):
    if isinstance(x,I):return x.record()
    if isinstance(x,F):return str(x)
    if isinstance(x,dict):return {str(k):serial(v)for k,v in x.items()}
    if isinstance(x,(tuple,list)):return [serial(v)for v in x]
    return x


def imax(*args):
    values=list(map(I,args))
    return I(max(v.lo for v in values),max(v.hi for v in values))


def two_cut_error(sharp,variation,outside):
    """Independent double-count sum through maximum count4 and its tails."""
    sharp,variation,outside=map(I,(sharp,variation,outside))
    assert 0<=sharp.lo<=sharp.hi<=variation.lo and outside.lo>=0
    d,v=sharp/2,variation/2
    assert d.hi<6 and (d*v).hi<36
    value=I(0)
    for k in range(5):
        for l in range(5):
            if k+l:
                value+=d**max(k,l)*v**min(k,l)/F(factorial(k)*factorial(l))
    value+=2*exp(v)*d**5/(120*(1-d/6))
    value+=(d*v)**5/(14400*(1-d*v/36))
    return exp(outside)*value


class JointReview:
    def __init__(self,rows,C,R,beta=2,caps=None):
        self.beta=F(beta);assert 1<=self.beta<=2
        self.rows=rows;self.C=C;self.R=R;self.N=len(rows)
        self.caps=[I(C)]*self.N if caps is None else list(map(I,caps))
        assert len(self.caps)==self.N
        assert all(1<=x.lo<=x.hi<=I(C).hi for x in self.caps)
        self.polarization=[r['vD']/((1+r['h'])*r['H'])for r in rows]
        self.f=[(self.beta-1)*c for c in self.polarization]
        self.e=[r['vD']/(1+r['h'])for r in rows]

    def multisets(self,k):
        return combinations_with_replacement(range(self.N),k)

    @lru_cache(maxsize=None)
    def joint(self,m):
        rows=[self.rows[i]for i in m]
        cap=prod((self.caps[i]for i in m),start=I(1))
        h=prod(1+r['h']for r in rows)-1
        chi=prod(1+r['chi']for r in rows)-1
        density=prod(r['M']for r in rows)
        raw=imax(0,1-h*(cap-1))
        assert raw.hi<=(cap/2).lo
        if raw.hi==0:
            ell=I(0)
        elif chi==0:
            ell=raw
        else:
            # Conjugate form, different from the evaluator's rationalized
            # quadratic root. It solves the same exact restoration bound.
            rad=(chi*(4*raw*(cap-raw)+cap**2*chi)).sqrt()
            quadratic=(2*raw+cap*chi-rad)/(2*(1+chi))
            ell=imax(0,raw/density,raw-cap*I(chi).sqrt()/2,quadratic)
        return dict(C=cap,ell=ell,eta=prod(1+r['eps']for r in rows)-1,
                    F=max(r['kf']for r in rows),E=max(r['ke']for r in rows))

    def choices(self,m,excluded=()):
        value=F(1);already=Counter(excluded)
        for i,count in Counter(m).items():
            r=self.rows[i]
            value/=factorial(count)
            for j in range(count):
                value*=max(F(0),r['starts']-F(already[i]+j,r['X']))
        return value

    @lru_cache(maxsize=None)
    def gain(self,m,family,background=()):
        d=self.joint(m);k=d[family]
        numerator=d['ell']/d['C']-k
        if family=='E':numerator-=d['eta']
        coefficient=self.f if family=='F' else self.e
        for degree in background:
            for extra in self.multisets(degree):
                choices=self.choices(extra,m)*prod(coefficient[i]for i in extra)
                if not choices:continue
                both=self.joint(tuple(sorted(m+extra)))
                error=k
                if family=='E':error+=both['eta']
                background_cap=prod((self.caps[i]for i in extra),start=I(1))
                increment=imax(0,both['ell']/d['C']-background_cap*error)
                numerator+=choices*increment
        value=imax(0,numerator/(1-k)-self.R)
        assert 0<=value.lo<=value.hi<1
        return value


def upper_prices(record,a):
    result=dict(repair=I(0),deletion=I(0),skew=I(0))
    da=F(a)-F(record['a']);assert da>=0
    for row in record['rows']:
        charges={}
        for term in row['terms']:
            length=term['product_log_upper']
            length=F(length['hi']if isinstance(length,dict)else length)
            charges[str(term['degree'])]=I(term['charge']['hi'])*exp(2*da*length)
        for kind,polynomial in row['comparison'].items():
            for degree,coefficient in polynomial.items():
                result[kind]+=F(coefficient)*charges[str(degree)]
    tail=json.loads((ROOT/'research/roadmap_2026_10_18/item12/upper_v2_local.json').read_text())['tail_comparison']
    cutoff=512*I(2).ln()
    for kind in ('repair','deletion'):
        for degree,coefficient in tail[kind].items():
            power=F(degree,2)if isinstance(degree,int)else F(degree)/2
            power-=2*F(a);assert power>1
            value=F(coefficient)*(exp(-power*cutoff)+exp(-(power-1)*cutoff)/(power-1))
            result[kind]+=value
            if kind=='repair':result['skew']+=value
    return result['repair']+result['deletion'],result['skew']


def review_coarse_tails(joint,left,right,q,threshold):
    """Independent pool-tail calculation, using no author coupon code."""
    rows=joint.rows;N=len(rows)
    pool={i for i,r in enumerate(rows)if r['X']>=threshold}
    assert pool
    worst=dict(rows[0],H=F(1),vD=F(0),starts=F(0))
    for key in('h','M','chi','eps','kf','ke'):
        worst[key]=max(rows[i][key]for i in pool)
    pool_cap=I(max(joint.caps[i].lo for i in pool),max(joint.caps[i].hi for i in pool))
    coarse=JointReview([*rows,worst],joint.C,joint.R,joint.beta,caps=[*joint.caps,pool_cap])
    def mass(values,k,excluded=()):
        total=sum((values[i]*rows[i]['starts']for i in pool),F(0))
        largest=max(values[i]/rows[i]['X']for i in pool)
        total-=sum((values[i]/rows[i]['X']for i in excluded if i in pool),F(0))
        value=F(1)
        for j in range(k):
            value*=max(F(0),total)/F(j+1)
            total-=largest
        return value
    extra={'F':{},'E':{}}
    for degree in(1,2):
        for m in joint.multisets(degree):
            data=joint.joint(m)
            for family,coeffs in(('F',joint.f),('E',joint.e)):
                k=data[family]
                raw=data['ell']/data['C']-k
                if family=='E':raw-=data['eta']
                uncut=raw/(1-k)-joint.R
                total=I(0)
                if uncut.lo>=0:
                    for bg_degree in(3,4):
                        enlarged=coarse.joint(m+(N,)*bg_degree)
                        correction=k+(enlarged['eta']if family=='E'else 0)
                        lower=imax(0,enlarged['ell']/data['C']-
                                   pool_cap**bg_degree*correction)/(1-k)
                        total+=mass(coeffs,bg_degree,m)*lower
                extra[family][m]=total
    fl=[c+l for c,l in zip(joint.f,left)]
    fr=[c+r for c,r in zip(joint.f,right)]
    eq=[c+qi for c,qi in zip(joint.e,q)]
    empty_ratio=max((joint.e[i]/eq[i]for i in pool if eq[i]),default=F(0))
    assert 0<=empty_ratio<=1
    meanF={};meanQ={}
    for degree in(5,6):
        data=coarse.joint((N,)*degree)
        meanF[degree]=data['ell']*(2*mass(joint.polarization,degree)+mass(fl,degree)+mass(fr,degree))
        meanQ[degree]=2*imax(0,data['ell']-data['C']*data['eta'])*\
                     (1-empty_ratio**degree)*mass(eq,degree)
    return dict(extra=extra,meanF=meanF,meanQ=meanQ)


def check(source,evidence,upper,a,K,*,law_parameter,bundle,root_variant='modular',
          background=(1,2),mean_degree=4,higher=True,anchor=None,tail_pool=None,
          legacy_first_stage=False,low_domain=None,invariant_error=False,invariant_orbits=False,
          piece_product_caps=False):
    a=F(a);anchor=a if anchor is None else F(anchor)
    beta=F(source['advance_reference_bracket']['beta']);assert 1<=beta<=2
    law_parameter=F(law_parameter);assert 0<=law_parameter<=1
    assert not invariant_orbits or invariant_error
    assert max(F(source['a']),F(upper['a']))<=a<=anchor<F('.001')
    assert isinstance(K,int)and K>0
    assert isinstance(mean_degree,int)and 1<=mean_degree<=6
    assert tuple(sorted(set(background)))==tuple(background)
    assert all(isinstance(d,int)and 1<=d<=4 for d in background)
    Q=int(source['middle']['Q'])
    source_low=bool(source.get('advance_native_grid',{}).get('low_domain',False))
    if low_domain is None:low_domain=source_low
    assert bool(low_domain)==source_low,'Local domain flag must match authenticated source.'
    if tail_pool is not None:
        assert isinstance(tail_pool,int)and tail_pool>=Q
        assert mean_degree<=4 and set(background)<={1,2}
    native_pieces=source['middle']['pieces']
    if not legacy_first_stage:
        assert source['orientation_split']['folded_one_stage'] is True
        for piece in native_pieces:
            local=piece['local'];weights=local['weights']
            mass=F(weights['vD'])+F(weights['vS'])
            coefficient=F(local['single_stage_folded_E']['coefficient']['hi'])
            assert F(local['first_norm3']['hi'])>=2*mass*coefficient
            assert F(local['variation2']['hi'])>=4*mass
            assert F(local['collision4']['lo'])==F(local['collision4']['hi'])==0
    assert native_pieces and int(native_pieces[0]['X'])==Q
    assert all(int(x['Y'])==int(y['X'])for x,y in zip(native_pieces,native_pieces[1:]))
    boundary=int(source['middle']['P'])
    assert int(native_pieces[-1]['Y'])==boundary==int(upper['start_P'])
    assert upper['rows']and int(upper['rows'][0]['X'])==boundary
    assert all(int(x['Y'])==int(y['X'])for x,y in zip(upper['rows'],upper['rows'][1:]))
    assert int(upper['rows'][-1]['Y'])==2**512
    selected_portfolio=next(p for p in evidence['portfolios']
        if p['budget_id']==source['exact_log_budget_middle']['budget_id'])
    assert len(selected_portfolio['bands'])==len(native_pieces)
    primitive=piece_inputs(source,evidence,root_variant)
    rows=[{k:int(v)if k=='X'else F(v)for k,v in r.items()}for r in primitive['rows']]
    assert Q>=(2**20 if low_domain else 2**24) and min(r['X']for r in rows)>=Q
    raw_provider=raw_ledgers
    if low_domain:
        from low_domain import raw_ledgers as raw_provider
    raw=raw_provider(source,law_parameter)
    assert len(rows)==len(raw['rows'])==len(native_pieces)
    raw_rows=[{k:F(v)for k,v in r['prices'].items()}for r in raw['rows']]
    budget=F(primitive['actual_budget'])
    t=exp(2*(a-F(source['a']))*budget)
    middle={k:t*F(source['middle'][k]['hi'])for k in('U0','positive','sharp','variation')}
    eu=exp(middle['U0'])
    first_error=(lambda d,v,u:d*exp(u+v))if legacy_first_stage else two_cut_error
    R=first_error(middle['sharp'],middle['variation'],middle['U0'])
    B=eu+R
    L=first_error(middle['sharp'],middle['variation'],middle['positive'])
    chosen={k:sum((t*r[k]for r in raw_rows),I(0))for k in raw_rows[0]}
    su,au=upper_prices(upper,a)
    S=chosen['SF']+chosen['SE']+chosen['other_s']+su+F('1e-12')
    A=chosen['GF']+chosen['GE']+chosen['other_a']+au+F('1e-12')
    q=[];left=[];right=[];old_matching=F(0);new_matching=F(0)
    for piece,r,rr,raw_row in zip(source['middle']['pieces'],rows,raw_rows,raw['rows']):
        assert int(piece['X'])==r['X']==raw_row['X']
        local=piece['local'];w={k:F(v)for k,v in local['weights'].items()}
        length=F(local.get('length',source['middle']['length']))
        assert length==F(source['middle']['length'])
        bound=direct.bound(r['X'],length,tuple(map(F,local['F']['weights'])))
        oldL=w['D']*bound['left_coefficient']-beta*w['vD']
        oldR=w['D']*bound['right_coefficient']-beta*w['vD']
        l=oldL+w['D']*F(raw_row['matching']['left']['upper'])
        rside=oldR+w['D']*F(raw_row['matching']['right']['upper'])
        assert min(oldL,oldR,l,rside)>=0
        cap=up((oldL+oldR)*r['i2'])+rr['matching_increment']
        assert (l+rside)*r['i2']<=cap
        old_matching+=up((oldL+oldR)*r['i2']);new_matching+=cap
        left.append(l/r['H']);right.append(rside/r['H'])
        qi=w['S']*(F(local['E']['symmetric_coefficient']['hi'])+
                   F(local['E']['skew_coefficient']['hi']))
        assert 2*qi*r['i2']<=rr['SE']+rr['GE']
        q.append(qi)
    assert old_matching==F(primitive['old_direct_matching_price'])
    assert new_matching==old_matching+sum(r['matching_increment']for r in raw_rows)
    Tk=t*new_matching
    T=Tk+chosen['SE']+chosen['GE']+chosen['other_s']+chosen['other_a']+su+au+F('1e-12')
    ta=exp(2*(anchor-F(source['a']))*budget)
    Ra=first_error(ta*F(source['middle']['sharp']['hi']),
                   ta*F(source['middle']['variation']['hi']),ta*F(source['middle']['U0']['hi']))
    individual_caps=None;product_cap_record=None
    if piece_product_caps:
        from piece_product_caps import caps_at
        individual_caps,product_cap_record=caps_at(source,evidence,anchor)
    joint=JointReview(rows,exp(2*anchor*budget),Ra,beta,caps=individual_caps)
    tails=review_coarse_tails(joint,left,right,q,tail_pool)if tail_pool is not None else None
    table=deepcopy(envelope_table(Q))
    checked=recertify_table(Q,law_parameter,bundle)
    for name,row in checked.get('E_only',{}).items():
        if name in('cross','aligned'):
            table['matching_pairs'][name]=row
        else:
            assert name in('E4','E6')
            table['even_matching']=[r for r in table['even_matching']if r['m']!=row['m']]+[row]
    general={(r['n'],r['m']):r for r in table['general'] if r['n']==0}
    for key,row in checked['general'].items():
        if key[0]>=1:general[key]=row
    general[2,0]=checked['pairs']['FF']
    general[1,1]=checked['pairs']['FE']
    bg=exp((middle['U0']-S/4)/beta)
    assert eu.lo>=bg.hi
    symmetric_delta=F(0)
    if invariant_error:
        assert not legacy_first_stage
        for piece in native_pieces:
            X=int(piece['X']);qq=F(1,X);rr=I(qq).sqrt()
            symmetric=((1+rr)**2+4*qq)/(1-3*qq)**2+qq/(1-2*qq)**2
            w=piece['local']['weights']
            coefficient=up(symmetric.hi)
            symmetric_delta+=up((F(w['vD'])+F(w['vS']))*coefficient*
                                F(piece['degree_charges'][2]['hi']))
        assert symmetric_delta<=F(source['middle']['sharp']['hi'])/2
    invariant_unit=(middle['sharp']/2-t*symmetric_delta)*bg if invariant_error else I(0)
    error_masses={}
    def envelope_cost(row,n,m):
        kh=F(row['kappa']);kb=F(row.get('invariant_kappa',row['kappa']))
        assert kh>=kb>=0
        mass1=F(0)
        if invariant_orbits and (n or row.get('envelope_family','').startswith('E-type-')):
            from invariant_orbit_mass import certify as orbit_mass
            mass1=F(orbit_mass(row,Q)['one_delta_invariant_mass'])
            error_masses[f'{n},{m}']=mass1
        elif invariant_error and n:
            mass1=F(invariant_coupling_mass(row,Q)['one_cut_invariant_mass'])
            error_masses[f'{n},{m}']=mass1
        remaining_error=F(row['mass'])*R-mass1*invariant_unit
        assert remaining_error.lo>=0
        return kb*eu+(kh-kb)*(eu-bg)+remaining_error
    LF,LE,RF,RE=(chosen[k]for k in('LF','LE','RF','RE'))
    def error_poly(n,m):
        # Split at the first remainder, instead of a binomial expansion.
        fpart=RF*sum((LF**j*(LF+RF)**(n-1-j)for j in range(n)),I(0))
        epart=RE*sum((LE**j*(LE+RE)**(m-1-j)for j in range(m)),I(0))
        return fpart*(LE+RE)**m+LF**n*epart
    discounts={};rejected={};costs={}
    def price_class(name,n,m,row,denominator):
        cost=envelope_cost(row,n,m)*chosen['BF']**n*chosen['BE']**m+B*error_poly(n,m)
        saving=(B*chosen['GF']**n*chosen['GE']**m-cost)/denominator
        costs[name]=cost/denominator
        (discounts if saving.lo>0 else rejected)[name]=saving
    for(n,m),row in general.items():
        price_class(f'{n},{m}',n,m,row,factorial(n)*factorial(m))
    for kind,row in table['matching_pairs'].items():
        price_class('EE_'+kind,0,2,row,4)
    for row in table['even_matching']:
        m=row['m'];price_class(f'0,{m}',0,m,row,factorial(m))
    assert '2,0'in discounts and 'EE_aligned'in discounts and 'EE_cross'in discounts
    prices={k:[t*r[k]for r in raw_rows]for k in('SF','SE','GF','GE','BF','BE')}
    variance={k:I(0)for k in('linear_F','linear_E','symmetric_F','symmetric_E','skew_F','skew_E')}
    tail_variance=I(0)
    kappas={'F':F(general[2,0]['kappa']),
            'E':F(table['matching_pairs']['aligned'].get('variance_kappa',
                    table['matching_pairs']['aligned']['kappa']))}
    aligned_e_selected_only=table['matching_pairs']['aligned'].get('variance_policy')=='selected_only_invariant'
    for family,sk in (('F','SF'),('E','SE')):
        ak='BF'if family=='F'else'BE'
        for m in joint.multisets(1):
            extra=tails['extra'][family][m]if tails else I(0)
            g=joint.gain(m,family,background)+extra
            assert g.hi<1
            variance['linear_'+family]+=g*prices[sk][m[0]]
            tail_variance+=extra*prices[sk][m[0]]
        for m in joint.multisets(2):
            denominator=2*prod(factorial(c)for c in Counter(m).values())
            extra=tails['extra'][family][m]if tails else I(0)
            g=joint.gain(m,family,background)+extra
            assert g.hi<1
            variance['symmetric_'+family]+=g*prod(prices[sk][i]for i in m)/denominator
            skew_gain=joint.gain(m,family)if family=='E'and aligned_e_selected_only else g
            variance['skew_'+family]+=skew_gain*kappas[family]*prod(prices[ak][i]for i in m)/denominator
            tail_variance+=extra*prod(prices[sk][i]for i in m)/denominator
            if family!='E'or not aligned_e_selected_only:
                tail_variance+=extra*kappas[family]*prod(prices[ak][i]for i in m)/denominator
    high={key:I(0)for key in('mixed_F','mixed_E','pure_F4','pure_E4')}
    if higher:
        k4={'F':F(general[4,0]['kappa']),
            'E':next(F(r.get('aligned_variance_kappa',r['kappa']))for r in table['even_matching']if r['m']==4)}
        for degree in(3,4):
            for m in joint.multisets(degree):
                denominator=2**(degree-1)*prod(factorial(c)for c in Counter(m).values())
                for family in('F','E'):
                    g=joint.gain(m,family)
                    # Positive polynomial in a formal skew-parity variable.
                    polynomial=[I(1)]
                    for i in m:
                        s,ak=prices['S'+family][i],prices['G'+family][i]
                        updated=[I(0)]*(len(polynomial)+1)
                        for j,c in enumerate(polynomial):
                            updated[j]+=c*s;updated[j+1]+=c*ak
                        polynomial=updated
                    mixed=sum((polynomial[j]for j in range(0,degree,2)),I(0))
                    high['mixed_'+family]+=g*mixed/denominator
                    if degree==4:
                        selected_class='4,0'if family=='F'else'0,4'
                        coefficient=(k4[family]*prod(prices['B'+family][i]for i in m)
                            if selected_class in discounts else
                            prod(prices['G'+family][i]for i in m))
                        high['pure_'+family+'4']+=g*coefficient/denominator
    variance['higher']=sum(high.values(),I(0))
    Dvar=sum(variance.values(),I(0))
    meanF={};meanQ={}
    for degree in range(1,mean_degree+1):
        ftotal=qtotal=I(0)
        for m in joint.multisets(degree):
            d=joint.joint(m);choices=joint.choices(m)
            fcoefficient=2*prod(joint.polarization[i]for i in m)
            fcoefficient+=prod(joint.f[i]+left[i]for i in m)
            fcoefficient+=prod(joint.f[i]+right[i]for i in m)
            ftotal+=choices*fcoefficient*d['ell']
            # Exact rational subtraction is the nonempty-Q coefficient.
            qcoefficient=prod(joint.e[i]+q[i]for i in m)-prod(joint.e[i]for i in m)
            assert qcoefficient>=0
            qtotal+=2*choices*qcoefficient*imax(0,d['ell']-d['C']*d['eta'])
        meanF[degree]=ftotal;meanQ[degree]=qtotal
    if tails:
        meanF.update(tails['meanF']);meanQ.update(tails['meanQ'])
    PF,PQ=sum(meanF.values(),I(0)),sum(meanQ.values(),I(0))
    mean_error=R*exp(Tk+chosen['SE']+chosen['GE'])
    RI=I(moment(a,Q,K).hi)
    J=B*exp(T)*RI**6/64
    x=RI*exp(-F(35,36)*I(K).ln())/2
    W=B*exp(S+A)*sum((comb(6,j)*x**j for j in range(1,7)),I(0))
    uniform=sum(discounts.values(),I(0))
    E=B*(exp(S)*(exp(A)+exp(-A))/2-1)-Dvar-uniform
    theta=(63*(L+E)+mean_error-PF-PQ)/64+J+W
    result=dict(status='PASS_INDEPENDENT_BETA_SIGNED_SCALAR',beta=beta,law_parameter=law_parameter,
        a=a,epsilon=a/71,Q=Q,K=K,root_variant=root_variant,restoration_anchor=anchor,
        background_degrees=background,mean_degree=mean_degree,higher_variance=higher,
        tail_pool=tail_pool,
        invariant_single_error=invariant_error,
        invariant_orbit_error=invariant_orbits,
        piece_product_caps=piece_product_caps,
        first_stage_bound='legacy_one_sharp'if legacy_first_stage else'grouped_both_cut_counts_degree4',
        budget=budget,theta=theta,closes=theta.hi<1,
        ledger=dict(B=B,R=R,L=L,U=middle['U0'],C=exp(2*a*budget),S=S,A=A,T=T,
                    D=Dvar+uniform,M=1+PF+PQ-mean_error,RI=RI),
        components=dict(E=E,J=J,W=W,variance=Dvar,uniform_discount=uniform,
                        positive_mean=PF,extra_mean=PQ,mean_error=mean_error,
                        upper_S=su,upper_A=au),
        discounts=discounts,rejected_discounts=rejected,class_costs=costs,
        variance=variance,higher_variance_components=high,
        mean_F_by_degree=meanF,mean_Q_by_degree=meanQ,
        joint_restorations=joint.joint.cache_info().currsize,
        scope='Independent scalar assembly; local laws, native piece inputs, upper arithmetic, and finite envelopes remain separately proved premises.')
    if tails:
        result['tail_coupons']=dict(pool=tail_pool,background_degrees=(3,4),mean_degrees=(5,6),
            mean_F=sum(tails['meanF'].values(),I(0)),mean_Q=sum(tails['meanQ'].values(),I(0)),
            variance=tail_variance,mean_F_by_degree=tails['meanF'],mean_Q_by_degree=tails['meanQ'])
    if invariant_error:
        result['invariant_error_coupon']=dict(symmetric_per_tag_at_source=symmetric_delta,
            unit_coupon=invariant_unit,masses=error_masses)
    if product_cap_record is not None:result['piece_product_cap_certificate']=product_cap_record
    result['independent_origin_sha256']='c11dc3b5307af8e1e47ddcff47a4ca7ee7fa3960fd5c36294602992bba08ddcb'
    return serial(result)


def compare(result,reference):
    checks={}
    for group in('ledger','components','discounts'):
        assert set(result[group])==set(reference[group]),(group,set(result[group])^set(reference[group]))
        for key,value in result[group].items():
            other=reference[group][key]
            overlap=max(F(value['lo']),F(other['lo']))<=min(F(value['hi']),F(other['hi']))
            assert overlap,(group,key,value,other)
            checks[group+'.'+key]=True
    lo=max(F(result['theta']['lo']),F(reference['theta']['lo']))
    hi=min(F(result['theta']['hi']),F(reference['theta']['hi']))
    assert lo<=hi,('theta',result['theta'],reference['theta'])
    if 'tail_coupons'in result:
        assert 'tail_coupons'in reference
        x,y=result['tail_coupons'],reference['tail_coupons']
        for name in('pool','background_degrees','mean_degrees'):
            assert x[name]==y[name]
        for name in('mean_F','mean_Q','variance'):
            assert max(F(x[name]['lo']),F(y[name]['lo']))<=min(F(x[name]['hi']),F(y[name]['hi']))
            checks['tail.'+name]=True
        for name in('mean_F_by_degree','mean_Q_by_degree'):
            for degree,value in x[name].items():
                other=y[name][degree]
                assert max(F(value['lo']),F(other['lo']))<=min(F(value['hi']),F(other['hi']))
                checks['tail.'+name+'.'+degree]=True
    return dict(status='PASS_INDEPENDENT_ASSEMBLY_OVERLAP',checks=len(checks)+1,
                theta_overlap=dict(lo=str(lo),hi=str(hi)))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for name in('source','evidence','upper','envelopes'):
        parser.add_argument('--'+name,type=Path,required=True)
    parser.add_argument('--t',default='3/10')
    parser.add_argument('--a');parser.add_argument('--K',type=int)
    parser.add_argument('--anchor');parser.add_argument('--author',type=Path)
    parser.add_argument('--background',type=int,nargs='*',default=[1,2])
    parser.add_argument('--mean-degree',type=int,default=4)
    parser.add_argument('--no-higher',action='store_true')
    parser.add_argument('--legacy-first-stage',action='store_true')
    parser.add_argument('--invariant-error','--invariant-single-error',
                        dest='invariant_error',action='store_true',default=None,
                        help='Use the proved one-total-delta invariant-coupling coupon.')
    parser.add_argument('--low-domain',action='store_true',default=None,
                        help='Use the separately proved local provider on Q>=2^20.')
    parser.add_argument('--invariant-orbit-error',action='store_true',default=None,
                        help='Retain same-sign reflected coupling orbits in the one-error coupon.')
    parser.add_argument('--piece-product-caps',action='store_true',default=None,
                        help='Restore with authenticated individual band product-log caps.')
    parser.add_argument('--tail-pool',type=int,default=2**31)
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    read=lambda p:json.loads(p.read_text())
    author=read(args.author)if args.author else None
    if author is not None:author=author.get('result',author)
    a=F(args.a or author['a']);K=args.K or author['K']
    anchor=args.anchor or(author['restoration_anchor']if author else str(a))
    result=check(read(args.source),read(args.evidence),read(args.upper),a,K,
        law_parameter=F(args.t),bundle=read(args.envelopes),
        background=tuple(args.background),mean_degree=args.mean_degree,
        higher=not args.no_higher,anchor=anchor,tail_pool=args.tail_pool,
        legacy_first_stage=args.legacy_first_stage,low_domain=args.low_domain,
        invariant_error=(args.invariant_error if args.invariant_error is not None else
                         bool(author and author.get('invariant_single_error',False))),
        invariant_orbits=(args.invariant_orbit_error if args.invariant_orbit_error is not None else
                          bool(author and author.get('invariant_orbit_error',False))),
        piece_product_caps=(args.piece_product_caps if args.piece_product_caps is not None else
                            bool(author and author.get('piece_product_caps',False))))
    if author is not None:result['author_comparison']=compare(result,author)
    paths=[Path(__file__),args.source,args.evidence,args.upper,args.envelopes,
        Path(piece_inputs.__code__.co_filename),Path(raw_ledgers.__code__.co_filename),
        Path(moment.__code__.co_filename),table_path(result['Q']),
        AREA/'envelopes/build_signed_table.py',
        AREA/'envelopes/singleton_psd_pairs.py',AREA/'envelopes/signed_higher.py',
        AREA/'envelopes/signed_pairs.py',AREA/'local/signed_law.py',
        FROZEN/'envelopes/weighted_frames.py']
    paths.extend([HERE/'envelope_domain.py',AREA/'local/low_domain.py',
                  AREA/'local/LOW_DOMAIN_AUDIT.md',HERE/'invariant_error_mass.py',
                  HERE/'INVARIANT_SINGLE_ERROR.md',HERE/'e_type_envelopes.py',
                  HERE/'E_FULL_BACKGROUNDS.md',HERE/'invariant_orbit_mass.py',
                  HERE/'INVARIANT_ORBIT_ERROR.md'])
    paths.extend([HERE/'piece_product_caps.py',HERE/'piece_cap_restoration.py',
                  HERE/'PIECE_PRODUCT_CAPS.md'])
    if args.author:paths.append(args.author)
    # Include the actual selected family implementations, including any
    # dynamically dispatched matrix envelope or lower-domain provider.
    for module in list(sys.modules.values()):
        filename=getattr(module,'__file__',None)
        if filename:
            p=Path(filename).resolve()
            if p.is_relative_to(ROOT)and p.is_file():paths.append(p)
    def canonical(path):
        path=path.resolve()
        try:return str(path.relative_to(ROOT))
        except ValueError:return str(path)
    result['input_sha256']={canonical(p):hashlib.sha256(p.read_bytes()).hexdigest()for p in sorted(set(paths))}
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(result['status'],'theta',result['theta']['hi'],'closes',result['closes'],flush=True)
    if author is not None:print(result['author_comparison'],flush=True)
