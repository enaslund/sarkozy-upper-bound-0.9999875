#!/usr/bin/env python3
"""Outward arithmetic for the direct F matching Gram proposal.
The local proof and global residual decomposition are documented separately.
No production computational module is imported. Existing saved local prices
remain premises for the unchanged reserved comparison and other records.
"""
from fractions import Fraction as F
from pathlib import Path
from math import isqrt
import argparse, hashlib, json
import independent_closing as I


def bound(X, L, weights):
    q=F(1,X);r=F(1,isqrt(X));low=1-14*q;Z=(1-q)*(1-2*q)
    I.require(q<=F(1,2**20),'Prime threshold')
    w,x,y,z=weights
    I.require(min(weights)>=0 and sum(weights)==1,'Orientation weights')
    b=1-2*(y+z);d=1-2*(x+z);f=1-2*(x+y)
    u=(-b,F(1),b);v=(-F(1),-d,-d)
    tau=F(31,32)
    aa=1/(tau*tau)+1+2*d*d;cc=tau*tau+1+2*b*b;off=b/tau+tau
    s0=I.root((aa+cc+I.root((aa-cc)**2+4*off*off))/2)
    d0L=s0*tau;d0R=s0/tau;d0=(d0L+d0R)/2
    gamma=I.root(1+q*(1+2*r)/(1-2*q))
    # ||V2*W+(V2*W)*|| / q. Absolute scalar coefficients are
    # positive monotone bounds, retaining the exact cancellation u+v.
    frame=(2+abs(b+1))/(1-q)+abs(1-d)*q/((1-q)*(1-2*q)) \
          +2*abs(b-d)*q*q/((1-q)*(1-2*q)) \
          +abs(2-b+d)*r/(1-q)
    oldrem=19/(Z*low)
    nonstar=2*abs(b)+1+2*abs(d)+4*abs(f)
    nstar=(1+8*r+(18/Z+144)*q)/low
    ez_per_q=nstar*(w*6*q/((1-4*q)*(1-5*q))
       +x*4/((1-4*q)*(1-5*q))
       +(4*y+8*z)/((1-7*q)*(1-4*q)*(1-5*q)))
    newrem=(2*nonstar/Z+144+abs(b-d))/low+ez_per_q
    leadnorm=gamma*(I.root(sum(t*t for t in u))+I.root(sum(t*t for t in v)))
    # Repair on the raw mixture's actual marginals, target old m0.
    eta0=2*q/((1-3*q)*(1-4*q))
    eta1=(4*w+6*x+4*y+8*z)*q/low
    rawcenter=leadnorm*r/low+newrem*q
    rho=(rawcenter+eta1*eta1)/(1-eta1)
    U=(eta0+eta1)/(1-eta1)
    I.require(0<=rho<1 and eta0<1 and eta1<1,'Actual conditional contraction')
    ell=U/(1-rho)
    K=I.root(16/(low*(1-eta1)**2))
    sup=U+K*ell
    I.require(2*sup<1,'Strict additive repair positivity')
    centered_raw_norm=rawcenter+14*q/low
    repair_per_q=2*(sup/q)*centered_raw_norm
    # Each displayed remainder equals q times a positive monotone function.
    common=frame*r/low+(oldrem+newrem+repair_per_q+2*eta0*eta0/q)*r
    dmL=(gamma*d0L/low+common)/(1-eta0)
    dmR=(gamma*d0R/low+common)/(1-eta0)
    dm=(dmL+dmR)/2
    # Deliberately coarse full centered Markov norms, enough for supports >=2.
    k0=(2*gamma/low+(oldrem+14/low+2*eta0/q+eta0*eta0/q)*r)/(1-eta0)
    k1=(leadnorm/low+(newrem+14/low+repair_per_q+2*eta0/q+eta0*eta0/q)*r)/(1-eta0)
    k=max(k0,k1)
    I.require(k*r<1,'Centered old/new block contractions')
    higher=2*k*k*r
    dmblockL=max(dmL,higher);dmblockR=max(dmR,higher)
    n=(L/I.log_lower_integer(X)).numerator//(L/I.log_lower_integer(X)).denominator
    H=I.exp_hi(n*eta0)
    physicalL=I.upper(H*dmblockL);physicalR=I.upper(H*dmblockR)
    physical=I.upper((physicalL+physicalR)/2)
    return dict(X=X,count=n,coefficient=physical,leading=I.upper(d0),
       local_actual_coefficient=I.upper(dm),higher_support_coefficient=I.upper(higher),
       density_upper=I.upper(H),old_centered_coefficient=I.upper(k0),
       new_centered_coefficient=I.upper(k1),repair_multiplier_error=I.upper(2*sup),
       gamma=I.upper(gamma),old_remainder_coefficient=I.upper(oldrem),
       new_remainder_coefficient=I.upper(newrem),repair_remainder_coefficient=I.upper(repair_per_q),
       left_coefficient=physicalL,right_coefficient=physicalR,tau=tau)


def replay(source,output,variant='weighted',selection_exponent=None):
    base=I.replay(source,variant=variant,tv_fraction=F(1,2),sharp_count=True,
                  selection_exponent=selection_exponent)
    raw=json.loads(source.read_text());L=F(raw['middle']['length'])
    oldF=F(0);newF=F(0);rows=[]
    for row in raw['middle']['pieces']:
        loc=row['local'];D=F(loc['weights']['D']);vD=F(loc['weights']['vD'])
        out=bound(row['X'],L,tuple(F(t) for t in loc['F']['weights']))
        price=I.hi(row['degree_charges'][0])
        old=I.upper(D*(I.hi(loc['F']['symmetric_coefficient'])+I.hi(loc['F']['skew_coefficient']))*price)
        new=I.upper(max(F(0),D*out['coefficient']-2*vD)*price)
        oldF+=2*old;newF+=2*new
        rows.append(dict(**{k:I.dec(v) if isinstance(v,F) else v for k,v in out.items()},
                         old_one_embedding_price=I.dec(old),new_one_embedding_price=I.dec(new)))
    exponent=I.upper(F(base['S'])+F(base['A'])-oldF+newF)
    I.require(exponent>=0,'Matching exponent nonnegative')
    B=F(base['B']);R=I.hi(raw['middle']['R'])
    matching=I.upper(B*I.exp_hi(exponent)*(R/2)**6)
    closing=I.upper(F(base['closing_upper'])-F(base['costs']['matching'])+matching)
    result=dict(status='PASS_CONDITIONAL_NEW_GRAM' if closing<1 else 'NO_CONTRACTION',
      epsilon=raw['c_density'],closing_upper=I.dec(closing),
      matching_upper=I.dec(matching),matching_exponent=I.dec(exponent),
      original_matching_upper=base['costs']['matching'],original_closing_upper=base['closing_upper'],
      old_F_matching_price=I.dec(oldF),new_F_matching_price=I.dec(newF),
      unchanged_reserved_upper=base['costs']['reserved'],rows=rows,
      source=str(source),source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
      script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
      proof_status='Direct-Gram local and global residual independently reviewed in coordinator/DIRECT_MATCHING_GRAM_REVIEW.md',
      selected_price_cap=base['selected_price_cap'],selected_price_exponent=base['selected_price_exponent'],
      scope='Conditional new comparison; no integrated source freeze or theorem promotion')
    output.write_text(json.dumps(result,indent=2)+'\n')
    return result

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--source',type=Path,required=True);p.add_argument('--output',type=Path,required=True)
    p.add_argument('--variant',choices=('weighted','modular','averaged','range'),default='weighted')
    a=p.parse_args();out=replay(a.source,a.output,a.variant)
    print(json.dumps({k:v for k,v in out.items() if k!='rows'},indent=2))
