#!/usr/bin/env python3
"""Common-star bound for the F skew on exactly two prime supports."""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import json
import sys
sys.dont_write_bytecode=True
from common_gram import I,less,serial


def two_support(q,r,cs,leading,prime_remainder):
    q,r,cs,leading,R=map(I.of,(q,r,cs,leading,prime_remainder))
    Z,h=(1-q)*(1-2*q),1-14*q
    e=2*q/((1-3*q)*(1-4*q))
    A=r*(1+q).sqrt()/(1-q)
    B=q/(1-q)*(1+4*q/((1-4*q)*(1-4*q))).sqrt()
    C=q/(1-3*q)+2*q*q/((1-3*q)*(1-6*q))+2*q*r/((1-6*q)*(1-2*q))
    gamma=1+A+B+C
    old_error=(19/(Z*h)+e*e/q+
               2*r*(14/h+2*e/q+e*e/q))/(1-e)
    cap=2*gamma*gamma+2*(gamma*R+(old_error+cs)*leading)*r+2*(old_error+cs)*R*q
    return dict(two_support_skew_over_q=cap,old_leading_remainder_over_q=old_error,
                four_feature_frame=gamma)


def matrix_gate():
    import sympy as s
    T=s.zeros(4);A=s.zeros(4)
    T[2,0]=T[0,2]=1
    for j in(1,3):A[j,0]=1;A[0,j]=-1
    H=s.kronecker_product(T,A)+s.kronecker_product(A,T)
    assert H.T==-H
    eigen=(-H*H).eigenvals()
    assert max(eigen)==4
    return {str(k):v for k,v in eigen.items()}


if __name__=='__main__':
    from raw_prices import prime_bounds
    out=[]
    for X in(2**24,21757358,23726568,25874006,28215802,39903170):
        b=prime_bounds(X)
        row=two_support(b['q'],b['r'],b['F_symmetric_over_q'],b['F_leading_over_r'],b['F_prime_remainder_over_q'])
        less(row['two_support_skew_over_q'],F(21,10))
        less(F(21,10),b['F_prime_remainder_over_q'])
        out.append(dict(X=X,**row))
    result=dict(status='PASS_TWO_SUPPORT_COMMON_STAR',matrix_spectrum=matrix_gate(),endpoints=out,
                script_sha256=sha256(Path(__file__).read_bytes()).hexdigest())
    Path(__file__).with_suffix('.json').write_text(json.dumps(serial(result),indent=2)+'\n')
    print(result['status'])
    for row in out:print(row['X'],float(row['two_support_skew_over_q'].hi))
