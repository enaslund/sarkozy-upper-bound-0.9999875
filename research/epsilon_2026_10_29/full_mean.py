"""Reconstruct the Astra positive mean on the repository's physical portfolio.

This is an arithmetic provider. Promotion also requires the labelled-energy
argument in MEAN_ALLOCATION.md and the complete closing review.
"""
from fractions import Fraction as F
from math import comb, factorial, isqrt

RATIO = F('2.004317')
SIGMA = F('.3842')
HSTAR = F('1.000003310')
ETA0, ZETA0 = F(211, 80), F(9, 4)


def eta(n):
    l, u = 1/RATIO, F(1, 2)
    return min(((1+l)**k*(1+u)**(n-k)-1)/
               (comb(k,2)*l*l+k*(n-k)*l*u+comb(n-k,2)*u*u)
               for k in range(n+1))


def zeta(n):
    l, u = 1/RATIO, F(1, 2)
    return min((1+l)**k*(1+u)**(n-k)/(k*l+(n-k)*u)
               for k in range(n+1))


def resources(case, source):
    rows = []
    for p, row, side in zip(source['middle']['pieces'], case.rows, case.chosen_sides):
        X = int(p['X'])
        w, v = F(p['local']['weights']['D']), F(p['local']['weights']['vD'])
        ratio = v/w+6*F(1,isqrt(X))/(1-F(3,X))
        sigma = min(side['left'],side['right'])/(w*row['H'])
        assert 2 <= v/w <= ratio <= RATIO
        assert sigma >= SIGMA and 1 <= row['H'] <= HSTAR
        assert case.q[len(rows)] >= w/(1+row['h'])
        rows.append(dict(X=X, ratio_upper=str(ratio), side_lower=str(sigma),
                         companion_cap=str(row['H'])))
    assert case.totals['BF'] == case.totals['BE']
    assert 2*case.totals['BE'] <= case.invariant_background_price <= case.mid['U0']
    # Unrestricted upper sums of the CHOSEN native lower-coupon coefficients.
    # These bound the coupon values, not an arbitrary actual prime sum.
    C=sum(r['starts']*r['vD']/(1+r['h']) for r in case.rows)
    Q=sum(r['starts']*q for r,q in zip(case.rows,case.q))
    D=sum(r['starts']*max(s['left'],s['right'])/r['H']
          for r,s in zip(case.rows,case.chosen_sides))
    up=lambda z:F(-((-z.numerator*10**30)//z.denominator),10**30)
    C,Q,D=map(up,(C,Q,D))
    refund=2*sum((C+Q)**n/factorial(n) for n in range(2,7))
    refund+=2*sum(D**n/factorial(n) for n in (2,4,6))
    return dict(rows=rows, ratio=str(RATIO), sigma=str(SIGMA), Hstar=str(HSTAR),
                C=str(C), Q=str(Q), D=str(D), refund_upper=str(up(refund)))


def allocation(I, x, U, V, Q, su=0, au=0, mean_error=0):
    """All arguments are common assigned prices, never isolated lower means."""
    assert x.lo >= 0 and V.lo >= 0 and V.hi <= U.lo
    y = SIGMA*x
    rho = 1+1/RATIO
    rhoH = 3*F(1,isqrt(Q))/(1-F(3,Q))
    w = U/(1+rhoH)
    em = ETA0*U.exp()+sum(((eta(j+2)-ETA0)*V**j/factorial(j)
                          for j in range(9)),I(0))
    oz = ZETA0*U.exp()+sum(((zeta(j+1)-ZETA0)*V**j/factorial(j)
                           for j in range(9)),I(0))
    kr = U.exp()+sum(((rho**j-1)*V**j/factorial(j)
                     for j in range(1,11)),I(0))
    parts = dict(alpha=x*x*(w.exp()-1-w)/(16*HSTAR**2*w*w),
                 matching=x*x*em/128,
                 odd_K=x*(y+y**3/6+y**5/120)*oz/64,
                 even_K=(y*y/2+y**4/24+y**6/720)*kr/64)
    parts['gross_middle'] = sum(parts.values(),I(0))
    su,au,mean_error=map(I,(su,au,mean_error))
    ce=su.exp()*(au.exp()+(-au).exp())/2-1
    co=su.exp()*(au.exp()-(-au).exp())/2
    ye=(y.exp()+(-y).exp())/2
    yo=(y.exp()-(-y).exp())/2
    parts['gross_upper']=(ce*(ye*kr+x*yo*oz)+co*(yo*kr+x*ye*oz))/64
    parts['upper_error']=mean_error*((su+au).exp()-1)/64
    return parts


def residuals(case, gain_cap=F(1,4)):
    """Conservative class gates; actual gain_cap is checked by the evaluator.

    Check individual words in the three odd-fold classes and the pure-fold
    classes before averaging variance deductions. The underlying chosen
    word caps must be audited separately.
    """
    classes=[]
    for (n,m),row in case.general.items():
        classes.append((f'{n},{m}',n,m,F(row.get('invariant_kappa',row['kappa']))))
    for name,row in case.envelopes['matching_pairs'].items():
        classes.append(('EE_'+name,0,2,F(row.get('invariant_kappa',row['kappa']))))
    for row in case.envelopes['even_matching']:
        classes.append((f'0,{row["m"]}',0,row['m'],F(row.get('invariant_kappa',row['kappa']))))
    assert len(classes)==16
    gates=[]
    for label,n,m,cap in classes:
        for j in (*range(11),'tail'):
            variance = cap*gain_cap if (n,m)==(2,0) or label=='EE_aligned' else F(0)
            if (n,m)==(4,0): variance=cap*gain_cap/8
            if (n,m)==(0,4):
                row=next(z for z in case.envelopes['even_matching'] if z['m']==4)
                variance=F(row.get('aligned_variance_kappa',row['kappa']))*gain_cap/8
            mean=F(0)
            if (n,m)==(2,0): mean+=4/HSTAR**2
            if (n,m)==(0,2): mean+=eta(j+2) if isinstance(j,int) and j<=8 else ETA0
            if m==1 and n in (1,3,5):
                mean+=SIGMA**n*(zeta(j+1) if isinstance(j,int) and j<=8 else ZETA0)
            if m==0 and n in (2,4,6):
                mean+=SIGMA**n*((1+1/RATIO)**j if isinstance(j,int) else 1)
            residual=63*(cap-variance)-mean
            assert residual>0,(label,j,residual)
            gates.append(dict(label=label,outside_degree=j,residual=str(residual)))
    wordwise=[]
    for n in (1,3,5):
        row=case.general[n,1]
        if n<5:
            assert min(map(F,row['unframed_caps'].values()))>=F(1,4)
        else:
            assert min(map(F,row['extra_E_count_caps']))>=F(1,4)
            assert F(row['aligned_invariant_cap'])>=F(1,4)
        for j in range(9):
            value=F(63,4)-SIGMA**n*zeta(j+1)
            assert value>0
            wordwise.append(str(value))
    even_wordwise=[]
    for n in (2,4,6):
        row=case.general[n,0]
        cap=F(row['kappa'])
        # With no matching coordinates the extra reflection fixes every
        # feature, so the cap is common to all words. Test an aligned word
        # before averaging its variance credit over the class: the quartic
        # credit here is cap/4, not the class-averaged cap/32 above.
        assert F(row.get('invariant_kappa',row['kappa']))==cap
        variance=cap*gain_cap if n in (2,4) else F(0)
        for j in (*range(11),'tail'):
            mean=SIGMA**n*((1+1/RATIO)**j if isinstance(j,int) else 1)
            if n==2:mean+=4/HSTAR**2
            value=63*(cap-variance)-mean
            assert value>0,(n,j,value)
            even_wordwise.append(dict(fold_degree=n,outside_degree=j,residual=str(value)))
    upper=[]
    for j in range(11):
        value=63-(1+1/RATIO)**j
        assert value>0
        upper.append(str(value))
    for j in range(9):
        value=63-zeta(j+1)
        assert value>0
        upper.append(str(value))
    return dict(class_gates=gates, odd_word_gates=wordwise,
                even_word_gates=even_wordwise, upper_gates=upper,
                minimum_class_residual=str(min(F(g['residual']) for g in gates)))
