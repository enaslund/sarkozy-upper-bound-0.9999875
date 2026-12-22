#!/usr/bin/env python3
"""Direct full-F norm bound, independent of its leading/remainder prices."""
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json
import sys
sys.dont_write_bytecode=True
from bundled_local import I,less,serial,local


def bound(X):
    assert X>=2**24
    q=I.of(F(1,X));r=I.of(F(1,isqrt(X)))
    prior=local(X)
    u=(2/(1-q)).sqrt();root2=I.of(2).sqrt();root5=I.of(5).sqrt()
    Z=(1-q)*(1-2*q);h=1-14*q
    e0q=2/((1-3*q)*(1-4*q));e0=e0q*q
    e1q=4/h;e1=e1q*q
    # All inequalities below have positive monotone endpoint formulas.
    conditional_small=(2/((1-2*q)*(1-3*q))).sqrt()
    conditional_large=(1+r)/(1-3*q)+q*r/((1-2*q)*(1-3*q))
    less(conditional_small,2)
    less(conditional_large,2)
    less(q*r*(1+4*q)/((1-q)*(1-4*q))+e0,3*q)
    less((1+r/(1-2*q))/(1-q),2)
    less((1+q*r/(1-2*q))/(1-q),2)
    star_mean=(1+r/(1-2*q))/(1-q)
    rho=r*(1+q).sqrt()/(1-q)
    a1_error=((2+2/(1-q)+u)*r+rho+1+2*q/(1-q)+u*q)/(1-2*q)
    alpha=(4*q/(1-2*q)**2+(1+r*a1_error)**2+u*u).sqrt()
    beta=(u*u+(u*r*(1+r)/(1-2*q))**2+
          (u*r*(conditional_small+r*star_mean))**2).sqrt()
    less(2*alpha*beta,8)
    # Four large and six small entries in the first two rows of F*V.
    # The last row uses its separately proved conditional star bounds.
    a_over_r=(1+r)/(1-q)
    b_over_q=(1+r)/((1-q)*(1-2*q))
    w0_over_q=e0q+r*(1+4*q)/((1-q)*(1-4*q))
    wz_over_q=(1+q*r/(1-2*q))/(1-q)
    feature_error_squared=(4*a_over_r*a_over_r+6*q*b_over_q*b_over_q+
        q*w0_over_q*w0_over_q+2*q*q*star_mean*star_mean+
        2*(conditional_large+q*star_mean)**2+q*wz_over_q*wz_over_q)
    feature_error=feature_error_squared.sqrt()
    # Weighted three-by-three block Schur bound for M C M*, retaining
    # the zero entries and individual signed-feature Gram bounds.
    Ebar=[[I.of(0),r*b_over_q,a_over_r,r*b_over_q,a_over_r,r*b_over_q],
          [r*b_over_q,I.of(0),r*b_over_q,a_over_r,r*b_over_q,a_over_r],
          [r*w0_over_q,q*star_mean,q*star_mean,
           conditional_large+q*star_mean,conditional_large+q*star_mean,r*wz_over_q]]
    M0=[[int(i==j)for j in range(6)]for i in range(3)]
    M0[2]=[0]*6
    C=[[0]*6 for _ in range(6)]
    for i,j,v in((0,3,2),(4,1,1),(2,1,1),(2,4,1),(0,5,1)):
        C[i][j]=C[j][i]=v
    H=[[sum((C[k][ell]*(M0[i][k]*Ebar[j][ell]+
                Ebar[i][k]*M0[j][ell]+r*Ebar[i][k]*Ebar[j][ell])
                for k in range(6)for ell in range(6)if C[k][ell]),I.of(0))
                for j in range(3)]for i in range(3)]
    weights=(F(1),F(95268,100000),F(51047,100000))
    rows=[sum((H[i][j]*weights[j]for j in range(3)),I.of(0))/weights[i]
          for i in range(3)]
    collision_compression=I.of(max(x.hi for x in rows))
    less(collision_compression,root5*(2*feature_error+feature_error_squared*r))
    less(collision_compression,73)
    compression=(2*alpha*beta+collision_compression)/(1-12*q)
    less(compression,84)
    a=(r+q)/(1-q);b=q*(1+r)/((1-q)*(1-2*q))
    c0=2/(1-q)+(6+2*r)*q/((1-q)*(1-2*q))
    core_norm=prior['common_gram']['core_over_q']
    less(core_norm,c0+root5*(1+2*a+3*b))
    less(core_norm,5)
    gap=root2-core_norm*r
    less(1,gap)
    # Concavity of sqrt bounds the old uniform leading coefficient by
    # sqrt(2)+2q. This is a coefficient gate, not endpoint subtraction.
    leading_excess=root2*(1+q/(1-2*q))/(2*(1-q))+1/(1-q)
    less(leading_excess,2)
    core_over_qr=leading_excess+compression+core_norm*core_norm/gap
    cross=(2/Z)*(34+6*r)+288*r/(1-q)
    nc=(8+(18/Z+144)*r)/h
    rho=r*(1+q).sqrt()/(1-q)
    rhop=q*(1+rho)/(1-2*q)
    old=(1+rho+rhop+(2/Z+36)*r)/h
    lead=((2+2*q*q/(1-2*q))/(1-q)).sqrt()+q/(1-q)
    raw=old+lead/h+prior['centered_difference_residual_over_q']*r
    invq=((18/Z+144)/h+e1q*e1)/(1-e1)
    inv=invq*q
    starq=(e0q+e1q)/(1-e1)
    ellq=starq/(1-inv)
    phiq=starq+invq*r*ellq/(1-e1).sqrt()
    repair_over_qr=2*e1q*ellq*r/(1-e1).sqrt()+2*phiq*raw
    theta_over_q=6*q/((1-4*q)*(1-5*q))
    full=(core_over_qr+cross+root2*(14+e0q))/(h*(1-e0))
    full+=theta_over_q*nc/(1-e0)+repair_over_qr/(1-e0)
    less(full,137)
    # Every >=2-prime exact support is already below 2.1/b (or 2/b).
    less(F(21,10)*r,root2)
    return dict(X=X,compression_over_qr=compression,
        uniform_core_over_q=core_norm,leading_excess_over_qr=leading_excess,
        feature_error_over_r=feature_error,
        collision_compression_over_qr=collision_compression,
        collision_schur_weights=weights,
        spectral_core_excess_over_qr=core_over_qr,
        post_core_cross_over_qr=cross,repair_over_qr=repair_over_qr,
        full_excess_over_qr=full,
        convenient_full_cap='sqrt(2)/sqrt(b)+137/b^(3/2)',
        leading_and_remainder_prices_unchanged=True)


if __name__=='__main__':
    result=dict(status='PASS_DIRECT_FULL_F_NORM_POSITIVE_GATES',
        rows=[bound(X)for X in(2**24,23726568,25429506,25874006,28215802,39903170)],
        script_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
        scope='Direct full-skew cap with unchanged leading/remainder decomposition; the complete scalar requires separate verification.')
    Path(__file__).with_suffix('.json').write_text(json.dumps(serial(result),indent=2)+'\n')
    print(result['status'])
    for row in result['rows']:print(row['X'],float(row['full_excess_over_qr'].hi))
