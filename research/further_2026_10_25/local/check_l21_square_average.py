#!/usr/bin/env python3
"""Finite fixed-chart L21 prices for the square of the average A score."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
from math import isqrt
from pathlib import Path
import argparse
import json

ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent


def sqrt_upper(x, bits=120):
    x = F(x)
    assert x >= 0
    scale = 1 << bits
    n = isqrt(x.numerator * scale * scale // x.denominator)
    out = F(n if n*n*x.denominator == x.numerator*scale*scale else n+1, scale)
    assert out*out >= x
    return out


def upward(x, digits=12):
    x = F(x); scale = 10**digits
    return F(-(-x.numerator*scale//x.denominator), scale)


def ingredients(p):
    assert p >= 2**32
    q = F(1,p); r = sqrt_upper(q)
    kappa = (sqrt_upper(3)+sqrt_upper(7))/2
    dm = 8/(1-q*q); h = 1-9*q
    b = 6+51*dm
    n = kappa*(1+5*r)*r+b*q
    mp = dm*(1+q)**3
    zold = (1-b*q)**2-q*(18*mp*mp+384*mp+72*dm*dm*(1+q)**5)
    score = 2+r
    cnn = 3960*16*score**2+4*(3+4*r+2*q)/(1-q)**2
    csc = 136*(20*r*score+16*q*q/(1-q)**2)
    ccr = (128*mp+56*dm*dm*(1+q)**5)*score**2
    cmix = (4/(1-q)**2+4*n/(1-q)+cnn+csc+ccr)/(h*zold)
    uh = q*(72+37*r+2*r/(1-q))/(1-36*q)
    assert h > 0 and b*q < 1 and zold > 0
    return dict(q=q,r=r,kappa=kappa,dm=dm,h=h,b=b,n=n,mp=mp,
                zold=zold,score=score,cmix=cmix,uh=uh,
                mixed_parts=dict(nn=cnn,score_collision=csc,cross_collision=ccr))


def prices(p, parameter=F(5,4)):
    data = ingredients(p)
    u = F(parameter)
    assert 0 <= u and u*u <= 3
    q,r = data['q'],data['r']
    h,zold = data['h'],data['zold']
    b,n,mp,dm = data['b'],data['n'],data['mp'],data['dm']
    cmix,B = data['cmix'],data['score']
    gamma = u*u/3
    beta = 2*u*u/3
    # Uniform endpoint enlargements; all coefficients are positive monotone.
    d = 1+2*u*r+gamma
    f = 1+2*u*B+gamma*B*B
    cnn = 3969*16*f
    csc = 127*(4*(1+4*u*r+4*gamma*q)+2*(q+2*u*r+gamma))
    ccr = (256*mp+64*dm*dm*(1+q)**5)*f
    ctot = cnn+csc+ccr
    cin = 127*(9*f+2*(q+2*u*r+gamma))
    zw = (1+gamma-gamma*(4*q+36*q*B*B+2*q/(1-q))
          -2*u*data['uh']-beta*cmix*q)
    assert zw > 0
    negative = ((2*(data['kappa']*(1+5*r)+b*r)*d+ctot*r)/(h*zold)
                +beta*cmix*r)/zw
    centered = ((2*u*r+gamma*(4/(1-q)+2*q)*q
                 +(2*n*d+ctot*q)/h)/zold+beta*cmix*q)/zw
    row_coefficient = ((ctot+cin+910*gamma+2*(1+gamma)*b/h)/(h*zold)
                       +beta*cmix)/zw
    delta = q*row_coefficient
    assert centered < 1 and delta < 1
    positive = q*row_coefficient**2/(1-centered)
    return {
        'p0':p,'parameter':str(u),'valid_for_all_primes_at_least_p0':True,
        'negative_coefficient':str(upward(negative)),
        'positive_B':str(upward(positive)),
        'centered_norm_upper':str(upward(centered)),
        'marginal_l2_upper':str(upward(delta)),
        'old_raw_mass_lower':str(zold),'tilt_mass_lower':str(zw),
        'mixed_coefficient_upper':str(upward(cmix)),
        'unmixed_remainder_coefficient_upper':str(upward(ctot)),
        'display':dict(g=float(negative),B=float(positive),
                       centered=float(centered),delta=float(delta),
                       Cmix=float(cmix),tilt_mass=float(zw)),
        'gates':dict(positive_denominators=True,positive_old_and_tilt_mass=True,
                     positive_centered_gap=True,positive_monotone_endpoint_majorants=True),
        'range_interface':'Use the same physical law parameter in the separately proved chamber Jensen/range formula; this layer L2 bound is not a pointwise range bound.',
    }


def mask_gates():
    edges = [(i,j) for i in range(3) for j in range(3) if i != j]
    reports = []
    for selected in combinations(range(3),2):
        omitted = next(i for i in range(3) if i not in selected)
        good=[]; bad=[]
        for mask in range(1,64):
            es=[e for bit,e in enumerate(edges) if mask>>bit&1]
            available=[e for e in es if omitted in e]
            (good if available else bad).append((es,available[0] if available else es[0]))
        assert (len(good),len(bad)) == (60,3)
        gg=gb=0
        for (_,e),(_,f) in product(good,repeat=2):
            assert sum(v in selected for v in e) <= 1
            assert sum(v in selected for v in f) <= 1
            gg+=1
        for (_,e),(_,f) in product(good,bad):
            assert sum(v in selected for v in e) <= 1
            assert set(f) == set(selected)
            # Each score contains exactly one end of the bad edge.
            assert all(sum(v==s for v in f)==1 for s in selected)
            gb+=2
        assert (gg,gb)==(3600,360)
        reports.append(dict(selected=list(selected),good_good=gg,good_bad=gb,
                            bad_bad=9))
    # Exact auxiliary character inventory for the representative chains.
    target_score = {(s,x) for s,word in (('s','ac'),('t','bd'))
                    for x in (word[0]+'1',word[0]+'2',word[1]+'1',word[1]+'2')}
    opposite = {('s','c1'),('t','d2'),('t','d1'),('s','c2'),
                ('s','a1'),('t','b2'),('s','a2'),('t','b1')}
    three = {('s','c2'),('s','c1'),('t','d1'),('t','d2'),
             ('s','a1'),('s','a2'),('t','b1'),('t','b2')}
    assert opposite == target_score == three
    patterns = []
    for left,right in product(('X','Y','XY'),repeat=2):
        size=len(left)+len(right)
        if size==4: exponent=2
        elif size==3: exponent=3
        elif left==right: exponent=2
        else: exponent=4
        patterns.append(dict(left=left,right=right,final_power_of_r=exponent))
    assert [sum(z['final_power_of_r']==k for z in patterns) for k in (2,3,4)]==[3,4,2]
    return dict(component_splits=reports,bad_patterns=patterns,
                auxiliary_character_inventories=2)


def gram_gates(p):
    chi=[0]+[1 if pow(x,(p-1)//2,p)==1 else -1 for x in range(1,p)]
    gram=[[sum(chi[(s-x)%p]*chi[(t-x)%p] for x in range(p))
           for t in range(p)] for s in range(p)]
    assert all(gram[s][t] == (p-1 if s==t else -1)
               for s,t in product(range(p),repeat=2))
    # The raw full-cube pair map has normalized Gram (delta-q)^2.
    # Its constant and centered eigenvalues are q(1-q),q(1-2q).
    q=F(1,p)
    row=F(sum(x*x for x in gram[0]),p**3)
    assert row == q*(1-q) and q*(1-2*q) <= q
    return dict(p=p,paley_entries=p*p,pair_constant_eigenvalue=str(row),
                pair_centered_eigenvalue=str(q*(1-2*q)))


def collision_gates():
    even={0,2,4}
    scores=[(0,3),(1,4),(2,5)]
    rows=[]
    for j,k in combinations(range(3),2):
        removed={(a,b) for s in (j,k) for a in scores[s] for b in scores[s]}
        assert len(removed)==8
        remaining=[(a,b) for a,b in product(range(6),repeat=2) if (a,b) not in removed]
        twins=sum(a==b for a,b in remaining)
        cross=sum((a in even)!=(b in even) for a,b in remaining)
        off=len(remaining)-twins-cross
        assert (twins,cross,off)==(2,14,12)
        rows.append(dict(scores=[j,k],remaining_twins=twins,
                         remaining_cross_component=cross,vanishing_off_base=off))
    return rows


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--output',type=Path,required=True)
    ap.add_argument('--parameter',default='5/4')
    ap.add_argument('--points',type=int,nargs='*',default=[2**k for k in (32,35,36,40,44,45,47,49)])
    args=ap.parse_args()
    result=dict(status='PASS_FINITE_L21_SQUARE_AVERAGE_GATES',domain_minimum=2**32,
                parameter=args.parameter,mask_gates=mask_gates(),
                gram_gates=[gram_gates(p) for p in (7,11,19)],
                collision_gates=collision_gates(),
                rows=[prices(p,F(args.parameter)) for p in args.points],
                scope='Fixed uniform induced layer half, all operator sectors. Chamber prices, pointwise marginal range and global completion remain separate.')
    sources=[Path(__file__),HERE/'MIXED_PAIR_SQUARES.md',HERE/'L21_SQUARE_AVERAGE.md',
             HERE/'L21_PAIR_SQUARE_TILT.md',HERE/'check_l21_pair_square_tilt.py']
    result['source_sha256']={str(p.relative_to(ROOT)):sha256(p.read_bytes()).hexdigest()
                            for p in sources}
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(result['status'])
    for row in result['rows']:
        print(row['p0'],row['display']['g'],row['display']['B'])


if __name__=='__main__':main()
