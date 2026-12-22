#!/usr/bin/env python3
"""Explicit raw-price continuation closing on a complete native construction.

Discovery results are conditional until the individual new proof interfaces
and the selected construction have received independent review.
"""
from fractions import Fraction as F
from copy import deepcopy
from functools import lru_cache
from math import factorial
from pathlib import Path
import hashlib
import json
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
sys.path[:0]=[str(HERE),str(HERE.parent/'local'),str(HERE.parent/'envelopes'),
             str(ROOT/'research/push_2026_10_24/tools')]
from prime_envelope import I,exp
from prime_moments import moment
from piece_data import compute as piece_inputs
from raw_prices import raw_ledgers
from actual_features import feature_bounds
from raw_envelopes import table as envelope_table
from restoration import Restoration
from background_variance import gain_tables,price_tables
from matching_mean import coupon
from chosen_f_mean import chosen_sides,coupon as chosen_f_coupon
from continuation_higher_variance import coupon as higher_variance_coupon
from coarse_tail_coupons import coupon as coarse_tail_coupon
from weighted_frames import compute as weighted_envelopes
from continuation import best_integer


def interval(record):
    return I(record['lo'],record['hi'])


def serial(value):
    if isinstance(value,I):return value.record()
    if isinstance(value,F):return str(value)
    if isinstance(value,dict):return {str(k):serial(v)for k,v in value.items()}
    if isinstance(value,(tuple,list)):return [serial(v)for v in value]
    return value


class Candidate:
    def __init__(self,source,evidence,*,root_variant='modular',
                 background_degrees=(),mean_degree=4,upper_file=None,
                 orientation=None,envelope_override=None,higher_variance=True,
                 tail_pool=None):
        self.source=source
        self.a0=F(source['a'])
        self.Q=int(source['middle']['Q'])
        assert self.a0==72*F(source['c']) and self.Q>=2**24
        native_pieces=source['middle']['pieces']
        assert int(native_pieces[0]['X'])==self.Q
        assert int(native_pieces[-1]['Y'])==int(source['middle']['P'])
        assert all(int(x['Y'])==int(y['X'])for x,y in zip(native_pieces,native_pieces[1:]))
        self.orientation=tuple(map(F,orientation or (0,0,0)))
        self.raw=raw_ledgers(source,orientation=self.orientation)
        self.raw_rows=[{k:F(v)for k,v in row['prices'].items()}for row in self.raw['rows']]
        self.totals={k:F(v)for k,v in self.raw['totals'].items()}
        self.pieces=piece_inputs(source,evidence,root_variant)
        self.rows=[{k:(int(v)if k=='X' else F(v))for k,v in row.items()}for row in self.pieces['rows']]
        self.budget=F(self.pieces['actual_budget'])
        self.old_matching=F(self.pieces['old_direct_matching_price'])
        self.feature=feature_bounds(self.Q)
        self.envelopes=deepcopy(weighted_envelopes(self.Q))
        if any(self.orientation):
            assert envelope_override is not None,'Mixed orientation requires certified pair envelopes'
            pure=raw_ledgers(source)
            self.pure_LF=F(pure['totals']['LF'])
            v,u,w=map(F,self.raw['F_arm_weights'])
            self.leading_alpha=(v+w)/2
            self.leading_delta=F(self.feature['Gamma_F'])*(
                abs(u)+abs(v-self.leading_alpha)+abs(w-self.leading_alpha))
        if envelope_override is not None:
            for j,row in enumerate(self.envelopes['general']):
                if(row['n'],row['m'])==(2,0):
                    self.envelopes['general'][j]=dict(envelope_override['FF'],n=2,m=0)
                if(row['n'],row['m'])==(4,0) and 'F4'in envelope_override:
                    self.envelopes['general'][j]=dict(envelope_override['F4'],n=4,m=0)
                if row['n']+row['m']==4 and row['n']>=1 and row['m']>=1:
                    key=f"F{row['n']}E{row['m']}"
                    if key in envelope_override:
                        self.envelopes['general'][j]=dict(envelope_override[key],n=row['n'],m=row['m'])
            self.envelopes['mixed']=dict(envelope_override['FE'],n=1,m=1)
        self.general={(row['n'],row['m']):row for row in self.envelopes['general']}
        self.general[1,1]=self.envelopes['mixed']
        self.background_degrees=tuple(background_degrees)
        self.mean_degree=mean_degree
        self.tail_pool=None if tail_pool is None else int(tail_pool)
        if self.tail_pool is not None:
            assert self.tail_pool==tail_pool and self.tail_pool>=self.Q
            assert not any(self.orientation)
            assert 1<=mean_degree<=4 and set(self.background_degrees)<={1,2}
            assert any(row['X']>=self.tail_pool for row in self.rows)
        self.higher_variance=higher_variance and not any(self.orientation)
        self.chosen_sides,self.chosen_matching_cap=chosen_sides(source,self.raw,self.rows)
        assert self.chosen_matching_cap<=self.old_matching+self.totals['matching_increment']
        self.mid={k:F(source['middle'][k]['hi'])for k in ('U0','positive','sharp','variation')}
        self.q=[F(piece['local']['weights']['S'])*(
            F(piece['local']['E']['symmetric_coefficient']['hi'])+
            F(piece['local']['E']['skew_coefficient']['hi']))for piece in source['middle']['pieces']]
        for q,row,raw in zip(self.q,self.rows,self.raw_rows):
            assert 2*q*row['i2']<=raw['GE']+raw['SE']
        upper_file=upper_file or HERE.parent/'upper_arithmetic/fine_upper.json'
        self.upper_path=Path(upper_file)
        self.upper=json.loads(self.upper_path.read_text())
        assert int(self.upper['rows'][0]['X'])==int(source['middle']['P'])
        assert int(self.upper['rows'][-1]['Y'])==2**512
        assert all(int(x['Y'])==int(y['X'])for x,y in zip(self.upper['rows'],self.upper['rows'][1:]))
        self.upper_a0=F(self.upper['a'])
        self.upper_hash=hashlib.sha256(self.upper_path.read_bytes()).hexdigest()
        self.tail=json.loads((ROOT/'research/roadmap_2026_10_18/item12/upper_v2_local.json').read_text())['tail_comparison']

    def basic(self,a):
        a=F(a)
        assert max(self.a0,self.upper_a0)<=a<F('.001')
        t=exp(2*(a-self.a0)*self.budget)
        U=t*self.mid['U0'];sharp=t*self.mid['sharp'];V=t*self.mid['variation']
        R=sharp*exp(U+V)
        B=exp(U)+R
        first=sharp*exp(t*self.mid['positive']+V)
        C=exp(2*a*self.budget)
        return dict(a=a,t=t,U=U,R=R,B=B,first=first,C=C)

    def upper_price(self,a):
        S=A=I(0)
        for row in self.upper['rows']:
            charges={}
            for term in row['terms']:
                length=term['product_log_upper']
                length=F(length['hi'])if isinstance(length,dict)else F(length)
                charges[int(term['degree'])]=I(term['charge']['hi'])*exp(2*(F(a)-self.upper_a0)*length)
            values={k:sum((F(c)*charges[int(d)]for d,c in poly.items()),I(0))
                    for k,poly in row['comparison'].items()}
            S+=values['repair']+values['deletion'];A+=values['skew']
        lp=512*I(2).ln()
        for kind in ('repair','deletion'):
            value=I(0)
            for degree,c in self.tail[kind].items():
                s=F(degree)/2-2*F(a)
                assert s>1
                value+=F(c)*(exp(-s*lp)+exp((1-s)*lp)/(s-1))
            S+=value
            if kind=='repair':A+=value
        return S,A

    @lru_cache(maxsize=8)
    def restoration(self,a):
        state=self.basic(a)
        system=Restoration(self.rows,state['C'],state['R'])
        gains=gain_tables(system,self.background_degrees)
        positive,positive_by_degree,positive_counts=chosen_f_coupon(
            system,self.chosen_sides,self.mean_degree)
        extra,by_degree,counts=coupon(system,self.q,self.mean_degree)
        tail_base=None
        if self.tail_pool is not None:
            pool=tuple(i for i,row in enumerate(self.rows)if row['X']>=self.tail_pool)
            tail_base=coarse_tail_coupon(system,self.chosen_sides,self.q,pool=pool)
            for family,table in gains.items():
                for selected in table:
                    table[selected]+=tail_base['background_extra'][family][selected]
                    assert 0<=table[selected].lo<=table[selected].hi<1
            positive+=tail_base['mean_F']
            extra+=tail_base['mean_Q']
            positive_by_degree.update(tail_base['mean_F_by_degree'])
            by_degree.update(tail_base['mean_Q_by_degree'])
        higher_base=None
        if self.higher_variance:
            kff4=F(self.general[4,0]['kappa'])
            kee4=next(F(row['kappa'])for row in self.envelopes['even_matching']if row['m']==4)
            prices=lambda key:[row[key]for row in self.raw_rows]
            higher_base=higher_variance_coupon(system,prices('SF'),prices('SE'),
                prices('GF'),prices('GE'),prices('BF'),prices('BE'),kff4,kee4)
        return dict(system=system,gains=gains,positive=positive,extra_mean=extra,
                    extra_by_degree=by_degree,positive_mean_terms=positive_by_degree,
                    positive_mean_counts=positive_counts,higher_base=higher_base,
                    tail_base=tail_base)

    def evaluate(self,a,K=1000000,restoration_anchor=None):
        a=F(a);anchor=F(restoration_anchor or a)
        assert anchor>=a
        z=self.basic(a);t,U,R,B,first=(z[k]for k in ('t','U','R','B','first'))
        totals={k:t*v for k,v in self.totals.items()}
        su,au=self.upper_price(a)
        S=totals['S_middle']+su+F('1e-12')
        A=totals['A_middle']+au+F('1e-12')
        Tk=t*self.old_matching+totals['matching_increment']
        T=totals['SE']+totals['GE']+totals['other_s']+totals['other_a']+Tk+su+au+F('1e-12')
        background=exp((U-S/4)/2)
        expU=exp(U)
        BF,BE,LF,LE,RF,RE,GF,GE=(totals[k]for k in ('BF','BE','LF','LE','RF','RE','GF','GE'))
        # The full-skew cap GF is proved independently. Its direct
        # spectral-gap bound may be smaller than LF+RF; the positive
        # remainder expansion must still use the separate LF and RF.
        def remainder(n,m):
            # Positive polynomial, evaluated independently of the full E cap.
            return sum((F(factorial(n),factorial(i)*factorial(n-i))*
                        F(factorial(m),factorial(j)*factorial(m-j))*
                        LF**(n-i)*RF**i*LE**(m-j)*RE**j
                        for i in range(n+1)for j in range(m+1)if i+j),I(0))
        def leading(row):
            kh=F(row['kappa']);kb=F(row.get('invariant_kappa',row['kappa']))
            assert kh>=kb>=0
            return kh*expU-(kh-kb)*background+F(row['mass'])*R
        discounts={};discarded={}
        for (n,m),row in self.general.items():
            cost=leading(row)*BF**n*BE**m+B*remainder(n,m)
            if any(self.orientation) and (n,m)not in ((2,0),(1,1)):
                alpha,delta=self.leading_alpha,self.leading_delta
                pure_LF=t*self.pure_LF
                # Expand the mixed leading part as alpha times the pure
                # operator plus a separately norm-bounded perturbation.
                # The pair rows above use their direct three-arm witnesses.
                perturbation=sum((F(factorial(n),factorial(i)*factorial(n-i))*
                    (alpha*pure_LF)**(n-i)*(delta*BF)**i*LE**m
                    for i in range(1,n+1)),I(0))
                cost=alpha**n*leading(row)*BF**n*BE**m+B*(perturbation+remainder(n,m))
            saving=(B*GF**n*GE**m-cost)/F(factorial(n)*factorial(m))
            if saving.lo>0:
                discounts[f'{n},{m}']=saving
            else:
                # Use the original full-norm bound for this whole degree
                # class. There is no variance credit here except FF.
                assert (n,m)!=(2,0),(n,m,saving.record())
                discarded[f'{n},{m}']=saving
        pairs=self.envelopes['matching_pairs']
        for kind,row in pairs.items():
            cost=leading(row)*BE**2+B*remainder(0,2)
            saving=(B*GE**2-cost)/4
            assert saving.lo>0,(kind,saving.record())
            discounts['EE_'+kind]=saving
        for row in self.envelopes['even_matching']:
            m=row['m']
            cost=leading(row)*BE**m+B*remainder(0,m)
            saving=(B*GE**m-cost)/factorial(m)
            if saving.lo>0:
                discounts[f'0,{m}']=saving
        restored=self.restoration(anchor)
        priced=lambda key:[t*row[key]for row in self.raw_rows]
        variance=price_tables(restored['gains'],priced('SF'),priced('SE'),
            priced('BF'),priced('BE'),F(self.general[2,0]['kappa']),F(pairs['aligned']['kappa']))
        higher_variance=dict(total=I(0))
        if self.higher_variance:
            assert '4,0'in discounts and '0,4'in discounts
            degree_values={k:t**k*v for k,v in restored['higher_base']['by_degree'].items()}
            higher_variance=dict(total=sum(degree_values.values(),I(0)),by_degree=degree_values,
                                maximum_gain=restored['higher_base']['maximum_gain'])
            variance['higher']=higher_variance
            variance['total']+=higher_variance['total']
        D=variance['total']+sum(discounts.values(),I(0))
        error=R*exp(Tk+totals['GE']+totals['SE'])
        mean=1+restored['positive']+restored['extra_mean']-error
        RI=I(moment(a,self.Q,K).hi)
        E=B*(exp(S)*(exp(A)+exp(-A))/2-1)-D
        J=B*exp(T)*(RI/2)**6
        W=B*exp(S+A)*((1+RI/2*exp(-F(35,36)*I(K).ln()))**6-1)
        theta=F(63,64)*(first+E)+J+W+(1-mean)/64
        result=dict(status='CONDITIONAL_COMPLETE_RAW_SCALAR',a=a,epsilon=a/71,Q=self.Q,K=K,
            orientation=self.orientation,tail_pool=self.tail_pool,
            budget=self.budget,root_variant=self.pieces['root_variant'],restoration_anchor=anchor,
            theta=theta,ledger=dict(B=B,R=R,L=first,U=U,C=z['C'],S=S,A=A,T=T,D=D,M=mean,RI=RI),
            components=dict(E=E,J=J,W=W,variance=variance['total'],uniform_discount=sum(discounts.values(),I(0)),
                positive_mean=restored['positive'],extra_mean=restored['extra_mean'],mean_error=error,
                upper_S=su,upper_A=au),discounts=discounts,discarded_discounts=discarded,variance=variance,
            raw_totals=totals,upper_sha256=self.upper_hash,
            scope='Complete scalar assembly from explicit new contracts; promotion awaits independent checks of the selected construction and proof interfaces.')
        if restored['tail_base']is not None:
            tail=restored['tail_base']
            extra_variance=price_tables(tail['background_extra'],priced('SF'),priced('SE'),
                priced('BF'),priced('BE'),F(self.general[2,0]['kappa']),F(pairs['aligned']['kappa']))
            result['tail_coupons']=dict(pool=self.tail_pool,background_degrees=(3,4),
                mean_degrees=(5,6),mean_F=tail['mean_F'],mean_Q=tail['mean_Q'],
                variance=extra_variance['total'],
                mean_F_by_degree=tail['mean_F_by_degree'],
                mean_Q_by_degree=tail['mean_Q_by_degree'])
        return serial(result)


def from_work(Q,budget_id=4,**kwargs):
    work=Path(Path('/tmp/sarkozy-continuation-work-path.txt').read_text().strip())
    item=work/'research/roadmap_2026_10_18/item12'
    tag=f'cont_q{Q}_b{budget_id}'
    return Candidate(json.loads((item/(tag+'_source.json')).read_text()),
                     json.loads((item/(tag+'_charges.json')).read_text()),**kwargs)


def optimize_index(result):
    """Unique optimum in the integer K of the fixed scalar majorant.

    As a function of log K, J is a positive exponential and W is a
    positive sum of negative-exponent exponentials, so strict convexity
    reduces the integer search to the two neighbors of its stationary point.
    The subsequent Candidate.evaluate call must reprice the full bound.
    """
    a=F(result['a']);k0=result['K']
    z={k:interval(v)for k,v in result['ledger'].items()}
    p,b=a/6,(35-a)/36
    j0=z['B']*exp(z['T'])*(z['RI']/2)**6
    cw=z['B']*exp(z['S']+z['A'])
    x0=z['RI']/2*exp(-F(35,36)*I(k0).ln())
    def model(k):
        ratio=I(F(k,k0)).ln()
        j=j0*exp(p*ratio);x=x0*exp(-b*ratio)
        return j+cw*((1+x)**6-1),p*j-6*b*cw*x*(1+x)**5
    return best_integer(model)


if __name__=='__main__':
    import argparse,time
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--Q',type=int,default=39903170)
    ap.add_argument('--budget',type=int,default=4)
    ap.add_argument('--a',default='243319543/312500000000')
    ap.add_argument('--background',type=int,nargs='*',default=[])
    ap.add_argument('--degree',type=int,default=4)
    ap.add_argument('--output',type=Path)
    ap.add_argument('--tail-pool',type=int)
    args=ap.parse_args();started=time.monotonic()
    case=from_work(args.Q,args.budget,background_degrees=args.background,mean_degree=args.degree,
                   tail_pool=args.tail_pool)
    result=case.evaluate(F(args.a))
    if args.output:args.output.write_text(json.dumps(result,indent=2)+'\n')
    print('RAW_CANDIDATE',args.Q,args.budget,args.a,result['theta']['hi'],
          'seconds',round(time.monotonic()-started,2),flush=True)
