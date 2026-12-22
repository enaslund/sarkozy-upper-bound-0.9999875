#!/usr/bin/env python3
"""Finite chamber-cut ledger for the positive average of three pair squares.

This module does not certify the layer cut or authorize a selected source.
The explicit product-map proof is in FINITE_L20_AVERAGE_SQUARE.md.
"""
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import argparse
import json
import sys
sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parents[3]
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'research/advance_2026_10_24/local'))
import l20_collision_balanced as old
import l20_rectangular as rect
I=rect.I


@lru_cache(None)
def initialize():
    old.L.initialize()


def negative_coefficient(lam):
    """Rational upper root of3g^3+lam*g^2-90g-26lam."""
    lo,hi=F(5),F(6)
    for _ in range(90):
        mid=(lo+hi)/2
        if 3*mid**3+lam*mid**2-90*mid-26*lam>=0:hi=mid
        else:lo=mid
    scale=10**15
    k=-((-hi.numerator*scale)//hi.denominator)
    out=F(k,scale)
    assert out*out>26 and 3*out**3+lam*out*out-90*out-26*lam>=0
    return out


@lru_cache(None)
def inputs(p):
    assert p>=2**30
    initialize()
    co=old.certify(p)
    rec=rect.rectangular_bound(p)
    q=F(1,p);r=1/I.of(p).sqrt()
    theta=(1-q)*(1-3*q)*(1-7*q)
    eta=11*r+2*q
    # Monotone lower bound for the actual conditioning probability,
    # whose exact value is h/(1-q).
    h=(1-4*q)*(1-5*q)
    a_hi=(1+eta)**2/(1-q)
    a_lo=(1-eta)*(1-eta-16*q)
    a_norm=rec['principal_singular_upper']
    m=rec['compressed_frame']['core_mean_error_bound']
    dk=((5*q+34*q*r+11*q**3)/theta).sqrt()+2*q
    da=((2+eta+16*q)*dk+15*q)/(1-q)
    astar=da/I.of(1-q).sqrt()
    a_feature=1+astar
    a_mean=(1+2*m+dk*dk)/(1-q)
    gz=rec['compressed_frame']['z_diagonal']
    z=gz.sqrt();c1=I.of(30).sqrt()
    N=rec['nonstar']['raw']
    k=rec['compressed_frame']['star_norm_over_r']
    D=co['collision'];eps=co['epsZ']
    assert a_lo.lo>0 and eps.lt(F(1,2))
    # Product U_S(t) U_A(s), after removing its sole constant large image.
    A=frozenset((0,1));core=range(4)
    density={2:F(1,1-q),3:F(4,(1-q)*(1-3*q)),4:F(16,theta)}
    b={0:I.of(1),1:I.of(0),2:I.of(q),3:2*r,4:2*r+q}
    product_rows=[]
    sum_residual=I.of(0)
    for size in(2,3,4):
        for word in combinations(core,size):
            S=frozenset(word);d=len(S^A);c=len(S&A);u=len(S|A)
            off=(2 if S==A else 1)*I.of(density[u]).sqrt()
            diagonal=((1 if d else 0)+c*r+q+b[size])/I.of(1-2*q).sqrt()
            const=I.of(0)if S==A else(b[d]+c*q+b[size]*q)/(r*I.of(1-q).sqrt())
            residual=(off*off+diagonal*diagonal+const*const).sqrt()
            sum_residual+=residual
            product_rows.append(dict(support=list(word),off=off,diagonal=diagonal,
                                     bounded_constant=const,residual=residual))
    Rw=1/I.of(1-q).sqrt()+I.of(density[3]).sqrt()
    Rz=(sum_residual+2*Rw)/I.of(15).sqrt()
    Rv=I.of(2).sqrt()/I.of(1-q).sqrt()
    Re=(F(4,1-q)+(2*r+2*q)**2/(1-2*q)).sqrt()
    hz0=1/I.of(15*(1-q)).sqrt();he0=1/I.of(1-q).sqrt()
    hz=hz0/r;he=he0/r
    # Linear score: all terms except the explicit centered pair leading
    # matrix and constant-to-feature ranks.
    rank_rank=r*(2*astar+astar*astar)
    rank_star_core=2*q*a_feature*(c1*Rz+2*Rw)
    rank_star_private=2*q*(c1*z*a_norm*Rv+2*(a_norm*Re+he*da))
    star_star_core=r**3*(30*(Rz*Rz+2*hz*Rz+hz*hz*q/(1-q))
                                  +4*c1*(Rz+hz)*Rw+4*Rw*Rw)
    star_star_private=r**3*(30*gz*Rv*Rv+4*c1*z*Rv*(Re+he)
                                  +4*(Re*Re+2*he*Re+he*he*q/(1-q)))
    nonstar_rank=2*a_feature*N
    nonstar_star_core=2*N*(c1*(hz0+Rz*r)+2*Rw*r)
    nonstar_star_private=2*N*(c1*z*Rv*r+2*(he0+Re*r))
    nonstar_nonstar=N*N/r
    raw_mean_correction=q*r*a_norm*a_norm
    linear_soft=(rank_rank+(2*rank_star_core+rank_star_private)/3
                 +(2*star_star_core+star_star_private)/3+nonstar_rank
                 +(2*nonstar_star_core+nonstar_star_private)/3
                 +nonstar_nonstar+raw_mean_correction)
    ell0=(2*c1*hz0*a_feature+2*he0*a_norm)/3
    ell_soft=ell0*r+linear_soft
    linear_Qnorm=r*(1+2*ell0)+linear_soft
    # Coincident pair sets in the independent soft row. The unordered
    # matching supplies the factor2 in each term.
    spike_private=512*a_mean*q*q/(1-q)
    spike_core=32*a_hi*(1+eta)**2*q*q/theta
    spike=(2*spike_core+spike_private)/3
    linear_collision=(2+r)*D+spike/(h*r)
    linear_raw=linear_soft/h+linear_collision
    ell_raw=ell_soft/I.of(h).sqrt()+linear_Qnorm*I.of(8*q/(1-q)).sqrt()/h+linear_collision
    # The whole-A auxiliary-diagonal argument, independent of N.
    c0=F(4,1-q)+2*q
    square_soft=4*q*a_norm*a_norm+256*c0*a_hi*q
    square_raw=square_soft/h+((2+r)**2-1)*D+spike/(h*q)
    square_error=square_raw/(1-eps)
    # Exact global mean from the two independent cyclic components.
    mean_linear=(72*q+37*q*r+2*q*r/(1-q))/(1-36*q)
    # Pointwise conditional first moment, used only for Jensen/range.
    denominator=(1-q)**4-16*r-144*q-512*q*r-512*q*q
    same=148*q+616*q*r+580*q*q
    core_cond=(same/denominator+2*q)/r
    gamma=(24*r+8*q)/(1-eta)
    d=16*q/(1-eta-16*q)
    private_cond=(4*q+(1+d)*gamma*gamma+d)/r
    soft_cond=(2*core_cond+private_cond)/3
    # Input core/private coincidences precede the actual-half compression.
    internal=128*q*a_hi*a_mean/(1-eta)
    # Multiply the exact conditional ratio by h_actual, then bound
    # h_actual*D<=D in both conservative directions.
    raw_row_low=a_lo*a_lo-internal-D
    conditional=(a_hi*a_mean*soft_cond+(2+r)*(internal+D)
                 +spike/r)/raw_row_low
    assert denominator.lo>0 and raw_row_low.lo>0
    # Old raw centered matrix, with its positive a tensor a rank retained.
    star_sum=c1*z+2
    base_soft=(2*r*da*star_sum+k*k*q+2*a_norm*N+2*k*r*N+N*N)
    base_raw=base_soft/h+D
    base_absolute_raw=base_raw+da*da/h
    frame=rect.base.frame(p)['Gamma']
    return dict(p=p,q=q,r=r,theta=theta,eta=eta,h=h,a_upper=a_hi,a_lower=a_lo,
                a_norm=a_norm,a_mean_upper=a_mean,a_minus_one_l2=da,
                centered_pair_multiplier_error=astar,N=N,old_normalizer_error=eps,
                old_variance=co['constant_coupling_squared'],
                product_rows=product_rows,Rz=Rz,Rw=Rw,Rv=Rv,Re=Re,
                base_raw=base_raw,base_absolute_raw=base_absolute_raw,
                linear_soft=linear_soft,linear_raw=linear_raw,
                linear_rank_coefficient=ell0,linear_centered_row=ell_raw/(1-eps),
                square_soft=square_soft,square_raw=square_raw,square_error=square_error,
                mean_linear=mean_linear,conditional_linear=conditional,
                score_bound=2+r,frame=frame,spike_mass=spike,
                linear_parts=dict(rank_rank=rank_rank,rank_star_core=rank_star_core,
                    rank_star_private=rank_star_private,star_star_core=star_star_core,
                    star_star_private=star_star_private,nonstar_rank=nonstar_rank,
                    nonstar_star_core=nonstar_star_core,nonstar_star_private=nonstar_star_private,
                    nonstar_nonstar=nonstar_nonstar,raw_mean_correction=raw_mean_correction),
                conditional_parts=dict(strict_core_denominator=denominator,same_side_numerator=same,
                    core=core_cond,private=private_cond,internal_collision=internal,
                    raw_row_lower=raw_row_low),old_negative=co['clean_g'])


def bound(p,parameter=F(1)):
    data=inputs(p);t=F(parameter);assert t>=0
    q=data['q'];r=data['r'];eps=data['old_normalizer_error']
    e=data['square_error'];mean=data['mean_linear'];ell=data['linear_centered_row']
    c=data['conditional_linear'];lam=2*t/(1+t*t)
    z=1+t*t-2*t*mean-t*t*e
    raw_z=(1-eps)*z
    assert z.lo>0 and (t*c).lt(1)
    d=((1+t*t)*data['old_variance'].sqrt()+2*t*ell+t*t*e)/z
    assert d.lt(1)
    remainder=(1+t*t)*data['base_raw']+2*t*data['linear_raw']+t*t*data['square_raw']
    g=negative_coefficient(lam)
    centered_negative=((1+t*t)*g*r*data['frame']+remainder)/raw_z
    absolute_remainder=remainder+(1+t*t)*(data['base_absolute_raw']-data['base_raw'])
    centered_norm=((1+t*t)*(I.of(30).sqrt()+lam/3)*r*data['frame']+absolute_remainder)/raw_z
    assert centered_norm.lt(1)
    full_negative=centered_negative+d*d/(1+centered_negative)
    positive_B=d*d/(q*(1-centered_norm))
    return dict(status='PASS_FINITE_L20_AVERAGE_SQUARE',p=p,parameter=t,
                effective_strength=lam,ideal_negative=g,normalizer_lower=z,
                centered_negative=centered_negative,centered_norm=centered_norm,
                full_negative_over_r=full_negative/r,positive_B=positive_B,
                single_variance=d*d,marginal_l2=d,
                range_multiplier=(1+t*data['score_bound'])**2/(1-t*c)**2,
                old_negative=data['old_negative'],
                gains_old=(full_negative/r).lt(data['old_negative']),inputs=data,
                scope='Chamber cut only. Layer cut and native completion are separate obligations; this is not a selected exponent input.')


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--points',nargs='*',type=int)
    ap.add_argument('--parameter',default='1')
    ap.add_argument('--parameters',nargs='*')
    ap.add_argument('--output',type=Path,required=True)
    args=ap.parse_args()
    points=args.points or[2**k for k in(32,35,36,38,40,44,47)]
    rows=[]
    for p in points:
        if args.parameters:
            candidates=[bound(p,F(t))for t in args.parameters]
            best=min(candidates,key=lambda v:v['full_negative_over_r'].hi)
            row=dict(p=p,old_negative=best['old_negative'],
                     chosen_parameter=best['parameter']if best['gains_old']else None,
                     candidates=candidates)
            print(p,str(row['chosen_parameter']),float(best['full_negative_over_r'].hi),flush=True)
        else:
            row=bound(p,F(args.parameter))
            print(p,float(row['full_negative_over_r'].hi),float(row['positive_B'].hi),
                  float((row['inputs']['linear_soft']/row['inputs']['q']).hi),flush=True)
        rows.append(row)
    paths=[Path(__file__),HERE/'FINITE_L20_AVERAGE_SQUARE.md',
           HERE/'FINITE_PAIR_SQUARE_REMAINDER.md',Path(old.__file__),Path(rect.__file__),
           ROOT/'paper/sections/record_2026_10_18/variance_linear.tex',
           ROOT/'analysis/balanced_trace_first_marginals_2026_10_25.md']
    result=dict(status='PASS_FINITE_L20_AVERAGE_SQUARE',
                rows=rect.base.V.B.to_jsonable(rows),
                source_sha256={str(p.relative_to(ROOT)):sha256(p.read_bytes()).hexdigest()for p in paths if p.exists()})
    args.output.write_text(json.dumps(result,indent=2)+'\n')


if __name__=='__main__':main()
