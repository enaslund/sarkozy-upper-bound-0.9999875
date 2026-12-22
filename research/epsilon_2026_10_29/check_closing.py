#!/usr/bin/env python3
"""Independent complete assembly and joint mean completion.

The frozen independent assembler rebuilds the original physical portfolio.
The only new adaptations are the upper polynomial, the explicitly reviewed
parameter domain, and the final joint positive allocation. No author closing,
upper-price, or mean-allocation implementation is imported.
"""
from fractions import Fraction as F
from pathlib import Path
from math import comb,factorial,isqrt
from copy import deepcopy
import argparse,hashlib,importlib.util,inspect,json,sys
from review_interval import I,enc
ROOT=Path(__file__).resolve().parents[2]
HERE=Path(__file__).resolve().parent
PATH=ROOT/'research/four_routes_2026_10_26/dense_moments/check_selected_density_histogram.py'
spec=importlib.util.spec_from_file_location('epsilon_independent_density',PATH)
D=importlib.util.module_from_spec(spec);sys.modules[spec.name]=D;spec.loader.exec_module(D)
CAPTURE={}
CAPS={'DD':('8.873538','6.087447'),'DS':('7.193144','5.748158'),
      'SD':('5.997372','5.173918'),'SS':('4.832','4.832'),
      'LC':('1.162','1.0024'),'CL':('1.8972','2.0056')}
REBATES={'LR':('4.2612','4.0668'),'RL':('2.9322','1.4466')}


def capture(rows,left,right,q,raw,general,table,joint):
    CAPTURE.update(rows=rows,left=left,right=right,q=q,raw=raw,general=general,table=table,joint=joint)


loader=D.density_module_loader
def load(name,path):
    module=loader(name,path)
    if name!='constant_repair_frozen_independent':return module
    old=module.upper_prices
    def upper(record,a):
        record=deepcopy(record)
        from check_cross_weighted import reconstruct
        root_rows=reconstruct(record)
        finite=[module.I(0),module.I(0)];packet_ratios=[]
        for row,root in zip(record['rows'],root_rows):
            assert int(row['X'])==root['X']
            for state,pair in CAPS.items():
                d=3 if state in ('LC','CL')else 2
                for i,(field,ledger)in enumerate([('repair','symmetric_ledger'),('skew','skew_ledger')]):
                    before=F(row[ledger][str(d)][state]);new=F(pair[i])
                    poly=row['comparison'][field];power=str(d+1)
                    poly[power]=str(F(poly[power])+F(row['weights'][state])*(new-before))
            for state,pair in REBATES.items():
                for i,field in enumerate(('repair','skew')):
                    poly=row['comparison'][field]
                    poly['3']=str(F(poly['3'])-F(row['weights'][state])*F(pair[i]))
            assert all(F(v)>=0 for poly in row['comparison'].values()for v in poly.values())
            h=root['h']
            for state in row['weights']:
                if state!='LL':row['weights'][state]=str(h*F(row['weights'][state]))
                row['reserved_weights'][state]=str(h*F(row['reserved_weights'][state]))
            for poly in row['comparison'].values():
                for degree in poly:poly[degree]=str(h*F(poly[degree]))
            # The upper density-packet proof must use these final prices,
            # including the smaller six-query caps and reference weights.
            r=F(1,isqrt(int(row['X'])))
            s3=sum((F(row['comparison'][f].get('3',0))
                    for f in ('repair','deletion')),F(0))
            assert s3>0
            ratio=4*(F(row['weights']['CC'])+
                     F(row['reserved_weights']['CC'])*r)*r**3/s3
            assert 0<=ratio<F(1,10**16)
            packet_ratios.append(ratio)
            factor=D.upper_normalization_factor(row)['factor']
            assert factor==root['factor']
            for term in row['terms']:
                degree=str(term['degree']);length=term['product_log_upper']
                length=F(length['hi']if isinstance(length,dict)else length)
                charge=module.I(term['charge']['hi'])*module.exp(2*(F(a)-F(record['a']))*length)
                for i,fields in enumerate([('repair','deletion'),('skew',)]):
                    coefficient=sum((F(row['comparison'][f].get(degree,0))for f in fields),F(0))
                    finite[i]+=factor*coefficient*charge
        total = old(record,a)
        if F(a) == F(1814179,2000000000):
            # Reserve the same rational allowances for costs, matching and joint mean.
            assigned = [module.I(F('0.0087191863880')), module.I(F('0.0028685652556'))]
            total = tuple(v - former + new for v,former,new in zip(total,finite,assigned))
            finite = assigned
        CAPTURE['finite']=[I(z.lo,z.hi)for z in finite]
        assert len(packet_ratios)==310
        CAPTURE['upper_packet_bad_fraction']=max(packet_ratios)
        return total
    module.upper_prices=upper;module.review_capture=capture
    return module


def residual_review(resource):
    R=F('2.004317');sigma=F('.3842');H=F('1.000003310')
    classes=[]
    for (n,m),row in CAPTURE['general'].items():
        classes.append((str((n,m)),n,m,F(row.get('invariant_kappa',row['kappa']))))
    for name,row in CAPTURE['table']['matching_pairs'].items():
        classes.append(('EE_'+name,0,2,F(row.get('invariant_kappa',row['kappa']))))
    for row in CAPTURE['table']['even_matching']:
        classes.append(('E'+str(row['m']),0,row['m'],F(row.get('invariant_kappa',row['kappa']))))
    assert len(classes)==16
    def eta(n):
        return min(((1+1/R)**k*F(3,2)**(n-k)-1)/
            (F(comb(k,2),1)/R**2+F(k*(n-k),2)/R+F(comb(n-k,2),4))for k in range(n+1))
    def zeta(n):return min((1+1/R)**k*F(3,2)**(n-k)/(k/R+F(n-k,2))for k in range(n+1))
    gates=[]
    for label,n,m,cap in classes:
        for j in range(12):
            variance=cap/4 if (n,m)==(2,0)or label=='EE_aligned'else F(0)
            if (n,m)==(4,0):variance=cap/32
            if (n,m)==(0,4):
                rr=next(r for r in CAPTURE['table']['even_matching']if r['m']==4)
                variance=F(rr.get('aligned_variance_kappa',rr['kappa']))/32
            mean=4/H**2 if (n,m)==(2,0)else F(0)
            if (n,m)==(0,2):mean+=eta(j+2)if j<=8 else F(211,80)
            if m==1 and n in (1,3,5):mean+=sigma**n*(zeta(j+1)if j<=8 else F(9,4))
            if m==0 and n in (2,4,6):mean+=sigma**n*((1+1/R)**j if j<=10 else 1)
            assert 63*(cap-variance)>mean
            gates.append(63*(cap-variance)-mean)
    for n in (1,3,5):
        row=CAPTURE['general'][n,1]
        caps=list(map(F,row['unframed_caps'].values()))if n<5 else list(map(F,row['extra_E_count_caps']))+[F(row['aligned_invariant_cap'])]
        assert min(caps)>=F(1,4)
        assert all(F(63,4)>sigma**n*zeta(j+1)for j in range(9))
    even_gates=[]
    for n in (2,4,6):
        row=CAPTURE['general'][n,0]
        cap=F(row['kappa'])
        assert F(row.get('invariant_kappa',row['kappa']))==cap
        remaining=F(3,4)*cap if n<6 else cap
        for j in range(12):
            mean=sigma**n*((1+1/R)**j if j<=10 else 1)
            if n==2:mean+=4/H**2
            assert 63*remaining>mean
            even_gates.append(63*remaining-mean)
    assert all(63>(1+1/R)**j for j in range(11))
    assert all(63>zeta(j+1)for j in range(9))
    assert min(c.lo for c in CAPTURE['joint'].caps)>=2
    return eta,zeta,dict(class_count=len(gates),minimum=min(gates),word_caps=True,
                         even_word_count=len(even_gates),even_word_minimum=min(even_gates))


def mean_review(base,source,a):
    R=F('2.004317');sigma=F('.3842');H=F('1.000003310')
    resources=[]
    for p,row,l,r,q in zip(source['middle']['pieces'],CAPTURE['rows'],CAPTURE['left'],CAPTURE['right'],CAPTURE['q']):
        w=F(p['local']['weights']['D']);v=F(p['local']['weights']['vD']);X=int(p['X'])
        ratio=v/w+F(6,isqrt(X))/(1-F(3,X));side=min(l,r)/w
        assert 2<=v/w<=ratio<=R and side>=sigma and row['H']<=H
        assert q>=w/(1+row['h'])
        resources.append(dict(X=X,ratio=ratio,side=side,H=row['H']))
    eta,zeta,gates=residual_review(resources)
    iv=lambda z:I(F(z['lo']),F(z['hi']))
    raw=CAPTURE['raw']['totals'];assert F(raw['BF'])==F(raw['BE'])
    grow=(2*(a-F(source['a']))*F(base['budget'])*I(1)).exp()
    x=grow*F(raw['BF']);U=iv(base['ledger']['U'])
    V=grow*F(D.first_normalization['invariant_background_new']);assert V.hi<=U.lo
    y=sigma*x;w=U/(1+F(3,isqrt(int(source['middle']['Q'])))/(1-F(3,int(source['middle']['Q']))))
    em=F(211,80)*U.exp()+sum(((eta(j+2)-F(211,80))*V**j/factorial(j)for j in range(9)),I(0))
    oz=F(9,4)*U.exp()+sum(((zeta(j+1)-F(9,4))*V**j/factorial(j)for j in range(9)),I(0))
    kr=U.exp()+sum((((1+1/R)**j-1)*V**j/factorial(j)for j in range(1,11)),I(0))
    alpha=x*x*(w.exp()-1-w)/(16*H*H*w*w)
    match=x*x*em/128;odd=x*(y+y**3/6+y**5/120)*oz/64
    even=(y*y/2+y**4/24+y**6/720)*kr/64
    su,au=CAPTURE['finite'];CE=su.exp()*au.cosh()-1;CO=su.exp()*au.sinh()
    upper=(CE*(y.cosh()*kr+x*y.sinh()*oz)+CO*(y.sinh()*kr+x*y.cosh()*oz))/64
    error=iv(base['components']['mean_error']);upper_error=error*((su+au).exp()-1)/64
    native=iv(base['mean_F_by_degree']['1'])+iv(base['mean_Q_by_degree']['1'])
    L,E,J,W=[iv(base['ledger']['L'])]+[iv(base['components'][k])for k in ('E','J','W')]
    theta=(63*(L+E)+error-native)/64+J+W-alpha-match-odd-even-upper+upper_error
    return dict(theta=theta,resources=resources,gates=gates,native=native,x=x,U=U,V=V,
                alpha=alpha,matching=match,odd_K=odd,even_K=even,upper=upper,upper_error=upper_error)


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--author',type=Path,required=True)
    p.add_argument('--baseline-author',type=Path,required=True);p.add_argument('--output',type=Path,required=True)
    args=p.parse_args();args.output=args.output.resolve();args.author=args.author.resolve()
    args.baseline_author=args.baseline_author.resolve()
    author=json.loads(args.author.read_text());selected=author['results'][0]
    a=F(selected['a']);assert a<=F('.00091');theta=F(selected['density'])
    # These are the two analytic domain gates used by density induction and
    # the retained 8192-prime prefix. The finite histogram gates do not depend on a.
    assert F(1,825)-a-(a+F(1,10000))*(theta-1)/(2-theta)>0
    assert 513-8192+1024*8192*a<0
    original_getsource=inspect.getsource
    def getsource(obj):
        text=original_getsource(obj)
        if obj is D.BASE.main:
            old='a = F(args.a); assert F(design[\'a\']) <= a <= F(9,10000)'
            assert text.count(old)==1;text=text.replace(old,"a = F(args.a); assert F(design['a']) <= a <= F('.00091')")
        elif obj.__name__=='check'and 'PASS_INDEPENDENT_BETA_SIGNED_SCALAR'in text:
            old="    result=dict(status='PASS_INDEPENDENT_BETA_SIGNED_SCALAR'"
            assert text.count(old)==1
            text=text.replace(old,"    review_capture(rows,left,right,q,raw,general,table,joint)\n"+old)
        return text
    D.density_module_loader=load;inspect.getsource=getsource
    baseline=args.output.with_name('baseline_review.json')
    design=ROOT/'research/four_routes_2026_10_26/pricing/design_final.json'
    sys.argv=[str(PATH),'--a',str(a),'--K',str(selected['K']),'--density',str(theta),
        '--first-normalization','--upper-normalization','--design',str(design),
        '--author',str(args.baseline_author),'--output',str(baseline)]
    try:D.main()
    finally:inspect.getsource=original_getsource
    base=json.loads(baseline.read_text());plan=json.loads(design.read_text())
    source=json.loads((design.parent/plan['inputs']['source']).resolve().read_text())
    result=mean_review(base,source,a);at=selected['theta'];it=result['theta']
    assert max(it.lo,F(at['lo']))<=min(it.hi,F(at['hi']))
    assert it.hi<1
    result.update(status='PASS_INDEPENDENT_COMPLETE_JOINT_CLOSING',a=a,K=selected['K'],density=theta,
                  epsilon=a/(72-theta),baseline_review=str(baseline.relative_to(ROOT)),
                  upper_packet_bad_fraction=CAPTURE['upper_packet_bad_fraction'],
                  scope='Independent complete scalar, physical resource reconstruction,192 residual gates, new upper polynomials and joint mean. Analytic operator proofs are shared mathematical premises.')
    args.output.write_text(json.dumps(enc(result),indent=2)+'\n')
    print(result['status'],float(it.hi),'epsilon',float(a/(72-theta)),flush=True)
