#!/usr/bin/env python3
"""Piece-dependent pure-F/unchanged-E raw price ledgers.

Read-only imports from the completed checkpoint.  This module writes only
its own continuation artifacts.  The API accepts any native source with
middle.pieces containing local and degree_charges, and X >= 2**24.
"""
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json
import sys
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
FROZEN=ROOT/'research/push_2026_10_24/local_law_audit'
sys.path.insert(0,str(FROZEN))
from check_pure_local import I,less,serial
from bundled_local import local
from exact_leading import leading_bound
from two_support_star import two_support
from full_skew_norm import bound as direct_full_skew_bound

GRID=10**30


def up(x):
    x=F(x)
    return F(-((-x.numerator*GRID)//x.denominator),GRID)


def upper(x):
    if isinstance(x,I):return up(x.hi)
    if isinstance(x,dict):return up(x['hi'])
    return up(x)


def log_lower_integer(X):
    k=X.bit_length()-1
    z=F(X-2**k,X+2**k)
    return 2*sum((k*F(1,3)**(2*j+1)+z**(2*j+1))/F(2*j+1)
                 for j in range(60))


def prime_bounds(X):
    assert X>=2**24
    old=local(X)
    q,r=I.of(F(1,X)),I.of(F(1,isqrt(X)))
    e=2*q/((1-3*q)*(1-4*q))
    pair_angle=q/(1-q)*(1+4*q/((1-4*q)*(1-4*q))).sqrt()
    jpair=(2/(1-pair_angle)).sqrt()*(r/(1-q)+2*q/((1-q)*(1-4*q)))
    remainder=old['skew_remainder_over_q']-12*r+2*jpair*r
    leading=leading_bound(q)
    # Exact actual pair marginals imply ||W||<=r, independently of e.
    raw_arm=I.of(1)
    Z=(1-q)*(1-2*q)
    ms=((1+I.of(2).sqrt())/(1-9*q)+7*q/(Z*(1-9*q)*(1-2*q)))/(1-q)
    es=((2+4*q*q/((1-2*q)*(1-2*q)))/((1-q)*(1-3*q))).sqrt()
    se=ms*r+2*q*es/(1-2*q)+q*r/((1-q)*(1-2*q))+18*q*r/((1-q)*(1-9*q))
    ae=(1+2*q)/((1-q)*(1-2*q))
    ke=3*r/(1-3*q)+se+ae
    # The old E operator is self-adjoint.  On two prime supports the
    # new tensor's skew has one symmetric factor, hence costs O(q*r).
    # On three or more supports the full centered cube costs O(r^3).
    new_symmetric_over_q=(3/(1-3*q)+ms+2*r*es/(1-2*q)
                         +q/((1-q)*(1-2*q))+18*q/((1-q)*(1-9*q)))
    erem4=2*new_symmetric_over_q*ae
    less(4/((1-q)*(1-2*q)),erem4)
    less(ke**3,erem4)
    # Higher-support F uses exact two-support symmetric/skew expansions;
    # on three or more supports the old/new centered cubes suffice.
    new=old['old_actual_over_r']+leading+(old['symmetric_over_q']+remainder)*r
    # For F, old is self-adjoint.  Exact two-support symmetrization
    # cancels old tensor old, leaving old*S+S*old+S*S+A*A.
    cs=old['symmetric_over_q'];ca=leading+remainder*r
    symmetric_pair=2*old['old_actual_over_r']*cs*r+cs*cs*q+ca*ca
    symmetric_three=(old['old_actual_over_r']**3+new**3)*r
    triangle_skew_pair=2*(old['old_actual_over_r']+cs*r)*ca
    less(symmetric_pair,cs)
    less(symmetric_three,cs)
    prime_remainder=remainder
    common_star=two_support(q,r,cs,leading,prime_remainder)
    skew_pair=common_star['two_support_skew_over_q']
    remainder=I.of(max(prime_remainder.hi,skew_pair.hi,symmetric_three.hi))
    assert remainder.hi>=skew_pair.hi and remainder.hi>=symmetric_three.hi
    less(new*r,1)
    less(ke*r,1)
    return dict(X=X,q=q,r=r,actual_pair_angle=pair_angle,
                actual_projection_over_qr=jpair,
                F_symmetric_over_q=old['symmetric_over_q'],
                F_leading_over_r=leading,F_remainder_over_q=remainder,
                F_prime_remainder_over_q=prime_remainder,
                F_arm_over_r=raw_arm,E_arm_over_r=I.of(1),
                F_direct_full_skew=direct_full_skew_bound(X),
                E_remainder_over_qr=erem4,
                E_new_centered_over_r=ke,
                F_two_support_symmetric_over_q=symmetric_pair,
                F_three_support_symmetric_over_q=symmetric_three,
                F_two_support_skew_over_q=skew_pair,
                F_two_support_triangle_over_q=triangle_skew_pair,
                F_two_support_common_star=common_star,
                F_repair_over_q=old['repair_over_q'],
                F_raw_difference_residual_over_q=old['centered_difference_residual_over_q'])


def matching_increment(X,length,bounds=None):
    bounds=bounds or prime_bounds(X)
    q,r=bounds['q'],bounds['r'];h=1-14*q;Z=(1-q)*(1-2*q)
    e=2*q/((1-3*q)*(1-4*q));gamma=(1+q*(1+2*r)/(1-2*q)).sqrt()
    quotient=F(length)/log_lower_integer(X)
    n=quotient.numerator//quotient.denominator
    H=1/(1-n*e)
    tau=I.of(F(31,32));b,d,f=map(I.of,('.6426372','.5181074','.1607446'))
    aa,cc,off=1/(tau*tau)+1+2*d*d,tau*tau+1+2*b*b,b/tau+tau
    s0=((aa+cc+((aa-cc)**2+4*off*off).sqrt())/2).sqrt()
    snew=I.of(6).sqrt()
    extra=F(0)
    if 'orientation' in bounds:
        x,y,z=map(F,bounds['orientation'])
        bn,dn=1-2*(y+z),1-2*(x+z)
        snew=(2+bn*bn+dn*dn+
              I.of((bn*bn-dn*dn)**2+(1+bn)**2).sqrt()).sqrt()
        extra=F(bounds['matching_extra_remainder_over_q'])
    cns=2*b+1+2*d+4*f
    newrem=19/(Z*h)+bounds['F_raw_difference_residual_over_q']
    surplus=2*cns+144+(b-d)-newrem-((1-b)+(b-d)*r)/((1-q)*h)-bounds['F_repair_over_q']-extra
    less(0 if extra else 100,surplus)
    sur=I.of(surplus.lo)
    left=H/(1-e)*(gamma*(snew-s0*tau)/h-sur*q/r)
    right=H/(1-e)*(gamma*(snew-s0/tau)/h-sur*q/r)
    less(0,left);less(0,right)
    return dict(left=left,right=right,average=(left+right)/2,
                common_surplus=surplus,count=n,density=H)


def raw_ledgers(source,orientation=None):
    """Return exact chosen piece caps and aggregate raw operator ledgers.

    G: full skew norm price. B: common raw arm price. L: full leading
    operator norm price. R: skew remainder
    price. All prices have precisely the exponent basis of degree_charges.
    There is no implicit t multiplier. Normalized aggregate R/G is NOT a
    uniform per-block relative remainder and must not be used as one.
    """
    if orientation is not None:
        orientation=tuple(map(F,orientation))
        assert len(orientation)==3 and min(orientation)>=0 and sum(orientation)<=F(1,10)
        if not any(orientation):orientation=None
    pieces=source['middle']['pieces'];output=[]
    totals={k:F(0)for k in ('GF','GE','BF','BE','RF','RE','LF','LE','SF','SE',
                          'other_s','other_a','matching_increment',
                          'old_F','old_E','old_SF')}
    for row in pieces:
        X=int(row['X']);loc=row['local'];w={k:F(v)for k,v in loc['weights'].items()}
        assert tuple(map(F,loc['F']['weights']))==tuple(map(F,('0.5803723','0.2409463','0.1786814','0')))
        I2,I3,I4=map(upper,row['degree_charges'])
        bnd=prime_bounds(X)
        if orientation is not None:
            from orientation_local import mixed_bounds
            bnd=mixed_bounds(X,orientation,bnd)
        length=F(loc.get('length',source['middle']['length']))
        direct=matching_increment(X,length,bnd)
        Lf=up(2*w['D']*upper(bnd['F_leading_over_r'])*I2)
        Rf=up(2*w['D']*upper(bnd['F_remainder_over_q'])*I3)
        # The direct full norm is independent of the retained leading/
        # remainder decomposition. For an optional mixture the whole
        # centered-operator telescope adds at most 8s/sqrt(b).
        mixed_extra=8*sum(orientation)if orientation is not None else F(0)
        full_coefficient=upper(bnd['F_direct_full_skew']['full_excess_over_qr'])
        direct_full=up(2*w['D']*((upper(I.of(2).sqrt())+mixed_extra)*I2+full_coefficient*I4))
        vals=dict(GF=min(Lf+Rf,direct_full),LF=Lf,RF=Rf,
                  BF=up(2*w['D']*I2),
                  SF=up(2*w['D']*(upper(bnd.get('F_symmetric_leading_over_r',0))*I2+
                                  upper(bnd['F_symmetric_over_q'])*I3)),
                  GE=2*up(w['S']*upper(loc['E']['skew_coefficient'])*I2),
                  BE=up(2*w['S']*I2),
                  LE=up(2*w['S']*I2/(1-F(1,X))),
                  RE=up(2*w['S']*upper(bnd['E_remainder_over_qr'])*I4),
                  SE=up(2*w['S']*upper(loc['E']['symmetric_coefficient'])*I2),
                  other_s=up(upper(loc['S3'])*I3+upper(loc['S4'])*I4),
                  other_a=up(upper(loc['A3'])*I3),
                  old_F=2*up(w['D']*upper(loc['F']['skew_coefficient'])*I2),
                  old_E=2*up(w['S']*upper(loc['E']['skew_coefficient'])*I2),
                  old_SF=up(2*w['D']*upper(loc['F']['symmetric_coefficient'])*I2),
                  matching_increment=up(2*w['D']*upper(direct['average'])*I2))
        assert vals['LF']>=vals['BF'] and vals['GF']>=vals['BF']
        assert vals['GF']<=vals['LF']+vals['RF']
        assert vals['GE']>=vals['BE']
        for k,v in vals.items():totals[k]+=v
        output.append(dict(X=X,prices={k:str(v)for k,v in vals.items()},
                           bounds=serial(bnd),matching=serial(direct)))
    totals['S_middle']=totals['SF']+totals['SE']+totals['other_s']
    totals['A_middle']=totals['GF']+totals['GE']+totals['other_a']
    return dict(status='PASS_RAW_PIECE_LEDGER_GATES',
                exponent_basis=str(source.get('a',source['middle'].get('a','unspecified'))),
                minimum_piece_start=min(int(x['X'])for x in pieces),
                orientation=[str(x)for x in (orientation or (0,0,0))],
                F_arm_weights=[str(x)for x in ((1-orientation[0]-orientation[2],
                    orientation[1]+orientation[2],1-orientation[0]-orientation[1]-2*orientation[2])
                    if orientation is not None else (1,0,1))],
                rows=output,totals={k:str(v)for k,v in totals.items()},
                scope='Raw chosen caps; retain separate G,B,L,R variables in positive envelope polynomials. Full G may be below L+R. These totals alone are not a global closing certificate.')


if __name__=='__main__':
    src=ROOT/'research/roadmap_2026_10_18/item12/generated_c9800_b49_source.json'
    result=raw_ledgers(json.loads(src.read_text()))
    result['source_sha256']=sha256(src.read_bytes()).hexdigest()
    result['script_sha256']=sha256(Path(__file__).read_bytes()).hexdigest()
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result['status'])
    print(json.dumps({k:float(F(v))for k,v in result['totals'].items()},indent=2))
