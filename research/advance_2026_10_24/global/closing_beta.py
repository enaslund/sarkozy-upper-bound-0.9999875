#!/usr/bin/env python3
"""Complete scalar assembly for the explicitly rebalanced Gram reference.

Every physical source weight is new. The inherited basic and upper-price
formulas are retained; the matching subtraction, positive background and
all restoration coefficients use the same stated beta.
"""
from fractions import Fraction as F
from pathlib import Path
from copy import deepcopy
from functools import lru_cache
from math import factorial
import hashlib,importlib.util,json,sys
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2];AREA=HERE.parent
spec=importlib.util.spec_from_file_location('advance_beta_base',HERE/'closing.py')
A=importlib.util.module_from_spec(spec);spec.loader.exec_module(A)
L=A.legacy
I,exp,serial,optimize_index=L.I,L.exp,L.serial,L.optimize_index
sys.path[:0]=[str(HERE),str(AREA/'envelopes')]
from index_moments import moment
from piece_data_beta import compute as piece_inputs,up
from beta_restoration import RestorationBeta,mean_f_coupon,mean_q_coupon,tail_coupon
from beta_higher_variance import components as higher_components,select as select_higher
from grouped_first_stage import check_source as check_grouped_source,error as grouped_error
from envelope_domain import feature_bounds as certified_features,envelope_table as certified_envelopes
from invariant_error_mass import certify as invariant_error_mass,symmetric_price
from invariant_orbit_mass import certify as invariant_orbit_mass
from piece_product_caps import caps_at as piece_caps_at
from piece_cap_restoration import RestorationProductCaps,tail_coupon as piece_tail_coupon


def chosen_sides(source,raw,rows,beta):
    result=[];total=F(0)
    for piece,record,row in zip(source['middle']['pieces'],raw['rows'],rows):
        loc=piece['local'];w={k:F(v)for k,v in loc['weights'].items()};X=int(piece['X'])
        dm=L.chosen_sides.__globals__['direct'].bound(X,F(loc.get('length',source['middle']['length'])),tuple(map(F,loc['F']['weights'])))
        oldL=w['D']*dm['left_coefficient']-beta*w['vD']
        oldR=w['D']*dm['right_coefficient']-beta*w['vD']
        left=oldL+w['D']*F(record['matching']['left']['upper'])
        right=oldR+w['D']*F(record['matching']['right']['upper'])
        assert min(oldL,oldR,left,right)>=0
        cap=up((oldL+oldR)*row['i2'])+F(record['prices']['matching_increment'])
        assert (left+right)*row['i2']<=cap
        total+=cap;result.append(dict(X=X,left=left,right=right,old_left=oldL,old_right=oldR,price_cap=cap))
    return result,total


class Candidate(L.Candidate):
    def __init__(self,source,evidence,*,raw,envelopes,law_parameter,upper_file,
                 background_degrees=(1,2),mean_degree=4,higher_variance=True,tail_pool=2**31,
                 invariant_single_error=False,invariant_orbit_error=False,
                 piece_product_caps=False):
        self.source=source;self.evidence=evidence
        self.piece_product_caps=bool(piece_product_caps)
        self.beta=F(source['advance_reference_bracket']['beta'])
        self.grouped_source_check=check_grouped_source(source)
        assert 1<=self.beta<=2
        self.a0=F(source['a']);self.Q=int(source['middle']['Q'])
        self.low_domain=source.get('advance_native_grid',{}).get('low_domain',False)
        assert self.a0==72*F(source['c'])and self.Q>=(2**20 if self.low_domain else 2**24)
        pieces=source['middle']['pieces']
        assert int(pieces[0]['X'])==self.Q and int(pieces[-1]['Y'])==int(source['middle']['P'])
        assert all(int(x['Y'])==int(y['X'])for x,y in zip(pieces,pieces[1:]))
        self.orientation=(F(0),)*3;self.law_parameter=F(law_parameter)
        self.raw=raw;self.raw_rows=[{k:F(v)for k,v in row['prices'].items()}for row in raw['rows']]
        self.totals={k:F(v)for k,v in raw['totals'].items()}
        self.pieces=piece_inputs(source,evidence,'modular')
        self.rows=[{k:(int(v)if k=='X'else F(v))for k,v in row.items()}for row in self.pieces['rows']]
        self.budget=F(self.pieces['actual_budget']);self.old_matching=F(self.pieces['old_direct_matching_price'])
        self.feature=certified_features(self.Q);self.envelopes=deepcopy(certified_envelopes(self.Q))
        for name,row in envelopes.get('E_only',{}).items():
            if name in('cross','aligned'):
                self.envelopes['matching_pairs'][name]=row
            else:
                assert name in('E4','E6')and row['m']==int(name[1:])
                self.envelopes['even_matching']=[r for r in self.envelopes['even_matching']if r['m']!=row['m']]+[row]
        self.selected_only_E_pair=self.envelopes['matching_pairs']['aligned'].get('variance_policy')=='selected_only_invariant'
        self.general={(row['n'],row['m']):row for row in self.envelopes['general']if row['n']==0}
        for (n,m),row in envelopes['general'].items():
            if n>=1:self.general[n,m]=dict(row,n=n,m=m)
        for kind,key in [('FF',(2,0)),('FE',(1,1))]:self.general[key]=dict(envelopes['pairs'][kind],n=key[0],m=key[1])
        self.invariant_orbit_error=bool(invariant_orbit_error)
        self.invariant_single_error=bool(invariant_single_error or invariant_orbit_error)
        self.invariant_error_masses={}
        self.orbit_error_rows={};self.orbit_error_masses={}
        self.invariant_error_price=None
        if self.invariant_single_error:
            self.invariant_error_price=symmetric_price(source)
            for key,row in self.general.items():
                if key[0]:
                    self.invariant_error_masses[key]=invariant_error_mass(row,self.Q)
        if self.invariant_orbit_error:
            catalog={f'{n},{m}':row for(n,m),row in self.general.items()if n}
            catalog.update({'EE_'+k:row for k,row in self.envelopes['matching_pairs'].items()
                            if row.get('envelope_family','').startswith('E-type-')})
            catalog.update({f'0,{row["m"]}':row for row in self.envelopes['even_matching']
                            if row.get('envelope_family','').startswith('E-type-')})
            for label,row in catalog.items():
                self.orbit_error_rows[id(row)]=label
                self.orbit_error_masses[label]=invariant_orbit_mass(row,self.Q)
        self.background_degrees=tuple(background_degrees);self.mean_degree=mean_degree
        self.higher_variance=bool(higher_variance);self.tail_pool=tail_pool
        if self.tail_pool is not None:
            assert self.mean_degree<=4
            assert set(self.background_degrees)<=set((1,2))
        if self.higher_variance:assert(4,0)in self.general
        self.chosen_sides,self.chosen_matching_cap=chosen_sides(source,raw,self.rows,self.beta)
        assert self.chosen_matching_cap<=self.old_matching+self.totals['matching_increment']
        self.mid={k:F(source['middle'][k]['hi'])for k in('U0','positive','sharp','variation')}
        self.q=[F(p['local']['weights']['S'])*(F(p['local']['E']['symmetric_coefficient']['hi'])+F(p['local']['E']['skew_coefficient']['hi']))for p in pieces]
        for qi,row,rawrow in zip(self.q,self.rows,self.raw_rows):assert 2*qi*row['i2']<=rawrow['GE']+rawrow['SE']
        self.upper_path=Path(upper_file);self.upper=json.loads(self.upper_path.read_text())
        assert int(self.upper['rows'][0]['X'])==int(source['middle']['P'])
        assert int(self.upper['rows'][-1]['Y'])==2**512
        assert all(int(x['Y'])==int(y['X'])for x,y in zip(self.upper['rows'],self.upper['rows'][1:]))
        self.upper_a0=F(self.upper['a']);self.upper_hash=hashlib.sha256(self.upper_path.read_bytes()).hexdigest()
        self.tail=json.loads((ROOT/'research/roadmap_2026_10_18/item12/upper_v2_local.json').read_text())['tail_comparison']

    def basic(self,a):
        a=F(a)
        assert max(self.a0,self.upper_a0)<=a<F('.001')
        t=exp(2*(a-self.a0)*self.budget)
        U=t*self.mid['U0'];sharp=t*self.mid['sharp'];V=t*self.mid['variation']
        R=grouped_error(sharp,V,U)
        first=grouped_error(sharp,V,t*self.mid['positive'])
        return dict(a=a,t=t,U=U,R=R,B=exp(U)+R,first=first,C=exp(2*a*self.budget))

    @lru_cache(maxsize=8)
    def restoration(self,a):
        state=self.basic(a);product_caps=None
        if self.piece_product_caps:
            caps,product_caps=piece_caps_at(self.source,self.evidence,a)
            system=RestorationProductCaps(self.rows,state['C'],state['R'],self.beta,caps=caps)
        else:
            system=RestorationBeta(self.rows,state['C'],state['R'],self.beta)
        gains=L.gain_tables(system,self.background_degrees)
        positive,positive_by_degree,positive_counts=mean_f_coupon(system,self.chosen_sides,self.mean_degree)
        extra,by_degree,counts=mean_q_coupon(system,self.q,self.mean_degree)
        tail_base=None
        if self.tail_pool is not None:
            pool=tuple(i for i,row in enumerate(self.rows)if row['X']>=self.tail_pool)
            tail_function=piece_tail_coupon if self.piece_product_caps else tail_coupon
            tail_base=tail_function(system,self.chosen_sides,self.q,pool=pool)
            for family,table in gains.items():
                for selected in table:
                    table[selected]+=tail_base['background_extra'][family][selected]
                    assert 0<=table[selected].lo<=table[selected].hi<1
            positive+=tail_base['mean_F'];extra+=tail_base['mean_Q']
            positive_by_degree.update(tail_base['mean_F_by_degree']);by_degree.update(tail_base['mean_Q_by_degree'])
        higher_base=None
        if self.higher_variance:
            kff4=F(self.general[4,0]['kappa'])
            kee4=next(F(row.get('aligned_variance_kappa',row['kappa']))for row in self.envelopes['even_matching']if row['m']==4)
            prices=lambda key:[row[key]for row in self.raw_rows]
            higher_base=higher_components(system,prices('SF'),prices('SE'),prices('GF'),prices('GE'),prices('BF'),prices('BE'),kff4,kee4)
        e_pair_gains={}
        if self.selected_only_E_pair:
            e_pair_gains={m:system.gain(m,'E',aligned=True)for m in system.multisets((2,))}
            assert all(0<=g.lo<=g.hi<1 for g in e_pair_gains.values())
        return dict(system=system,gains=gains,positive=positive,extra_mean=extra,
                    product_caps=product_caps,
                    selected_only_E_pair_gains=e_pair_gains,
                    extra_by_degree=by_degree,positive_mean_terms=positive_by_degree,
                    positive_mean_counts=positive_counts,higher_base=higher_base,tail_base=tail_base)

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
        background=exp((U-S/4)/self.beta)
        assert (U-S/4).lo>0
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
        invariant_error_coupons={}
        def leading(row):
            kh=F(row['kappa']);kb=F(row.get('invariant_kappa',row['kappa']))
            assert kh>=kb>=0
            value=kh*expU-(kh-kb)*background+F(row['mass'])*R
            key=(row.get('n',0),row.get('m',0))
            label=self.orbit_error_rows.get(id(row))
            if label is not None or key in self.invariant_error_masses:
                if label is not None:
                    mass=F(self.orbit_error_masses[label]['one_delta_invariant_mass'])
                else:
                    label=f'{key[0]},{key[1]}'
                    mass=F(self.invariant_error_masses[key]['one_cut_invariant_mass'])
                saving=F(self.invariant_error_price['one_delta_price_saving'])
                coupon=mass*background*t*saving
                assert coupon.hi<=(F(row['mass'])*R).lo
                invariant_error_coupons[label]=coupon
                value-=coupon
            return value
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
        variance=L.price_tables(restored['gains'],priced('SF'),priced('SE'),
            priced('BF'),priced('BE'),F(self.general[2,0]['kappa']),F(pairs['aligned']['kappa']))
        if self.selected_only_E_pair:
            cap=F(pairs['aligned']['variance_kappa']);be=priced('BE')
            assert cap==F(pairs['aligned']['invariant_kappa'])
            replacement=sum((cap*restored['selected_only_E_pair_gains'][tuple(sorted((i,j)))]*be[i]*be[j]/4
                             for i in range(len(be))for j in range(len(be))),I(0))
            variance['total']+=replacement-variance['skew_E']
            variance['skew_E']=replacement
        higher_variance=dict(total=I(0))
        if self.higher_variance:
            higher_variance=select_higher(restored['higher_base'],t,
                envelope_F='4,0'in discounts,envelope_E='0,4'in discounts)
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
        result=dict(status='CONDITIONAL_REBALANCED_REFERENCE_SCALAR',beta=self.beta,law_parameter=self.law_parameter,a=a,epsilon=a/71,Q=self.Q,K=K,
            first_stage_variant='grouped_both_cut_counts_degree4',
            invariant_single_error=self.invariant_single_error,
            invariant_orbit_error=self.invariant_orbit_error,
            piece_product_caps=self.piece_product_caps,
            aligned_E_variance_policy='selected_only_invariant'if self.selected_only_E_pair else'positive_background',
            orientation=self.orientation,tail_pool=self.tail_pool,
            budget=self.budget,root_variant=self.pieces['root_variant'],restoration_anchor=anchor,
            theta=theta,ledger=dict(B=B,R=R,L=first,U=U,C=z['C'],S=S,A=A,T=T,D=D,M=mean,RI=RI),
            components=dict(E=E,J=J,W=W,variance=variance['total'],uniform_discount=sum(discounts.values(),I(0)),
                positive_mean=restored['positive'],extra_mean=restored['extra_mean'],mean_error=error,
                upper_S=su,upper_A=au),discounts=discounts,discarded_discounts=discarded,variance=variance,
            raw_totals=totals,upper_sha256=self.upper_hash,
            scope='Complete scalar assembly from explicit new contracts; promotion awaits independent checks of the selected construction and proof interfaces.')
        if self.piece_product_caps:
            result['restoration_product_caps']=restored['product_caps']
        if self.invariant_single_error:
            result['invariant_error']=dict(price=self.invariant_error_price,
                masses={f'{n},{m}':row for(n,m),row in self.invariant_error_masses.items()},
                orbit_masses=self.orbit_error_masses,
                leading_coupons=invariant_error_coupons)
        if restored['tail_base']is not None:
            tail=restored['tail_base']
            extra_variance=L.price_tables(tail['background_extra'],priced('SF'),priced('SE'),
                priced('BF'),priced('BE'),F(self.general[2,0]['kappa']),F(pairs['aligned']['kappa']))
            if self.selected_only_E_pair:
                extra_variance['total']-=extra_variance['skew_E']
                extra_variance['skew_E']=I(0)
            result['tail_coupons']=dict(pool=self.tail_pool,background_degrees=(3,4),
                mean_degrees=(5,6),mean_F=tail['mean_F'],mean_Q=tail['mean_Q'],
                variance=extra_variance['total'],
                mean_F_by_degree=tail['mean_F_by_degree'],
                mean_Q_by_degree=tail['mean_Q_by_degree'])
        return serial(result)

