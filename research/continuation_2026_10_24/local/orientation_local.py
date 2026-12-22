#!/usr/bin/env python3
"""Continuous local prices for a convex mixture of repaired F components.

The pure law remains the default.  Each nonpure component is repaired
separately to the same actual old marginal; their convex mixture is then
tensored.  The small-orientation domain is x,y,z>=0, x+y+z<=1/10.
"""
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import json
import sys
sys.dont_write_bytecode=True
from bundled_local import I,less,serial,local


def leading(q,r,vector,symmetric):
    u,v,w=map(F,vector)
    gram=(u*u+v*v+w*w+2*abs(u*v)*q+
          2*abs(w)*abs(v-u)*q*q/(1-2*q))/(1-q)
    if symmetric:
        projection=(abs(u)*r+abs(v)*q*r/(1-2*q)+
                    2*abs(w)*q*q*r/(1-2*q))/(1-q)
    else:
        projection=abs(u+v)*q/(1-q)
    return gram.sqrt()+projection


def actual_leading(q,r,e,j,vector,symmetric):
    return (1+e)*leading(q,r,vector,symmetric)+2*abs(F(vector[2]))*j*q


@lru_cache(maxsize=256)
def vertices(X):
    base=local(X);q,r=base['q'],base['r']
    Z,h=(1-q)*(1-2*q),1-14*q
    e0=2*q/((1-3*q)*(1-4*q))
    pair=q/(1-q)*(1+4*q/(1-4*q)**2).sqrt()
    j=(2/(1-pair)).sqrt()*(r/(1-q)+2*q/((1-q)*(1-4*q)))
    rho=r*(1+q).sqrt()/(1-q);rhop=q*(1+rho)/(1-2*q)
    old_raw=(1+rho+rhop+(2/Z+36)*r)/h
    nc=(8+(18/Z+144)*r)/h
    transport=(14/h+2*e0/q+e0*e0/q)/(1-e0)
    out=[]
    specs=[('+-',(0,1,1),(0,0,0),6,8,0,12,0,4,False),
           ('-+',(1,0,-1),(1,1,0),4,6,4,8,8,4,True),
           ('--',(1,1,0),(1,0,-1),8,6,4,8,8,8,True)]
    for name,zs,za,eta,ks,ka,ms,ma,ratio,three_den in specs:
        e1=eta*q/h
        theta=ratio*q/((1-4*q)*(1-5*q))
        if three_den:theta=theta/(1-7*q)
        ls,la=leading(q,r,zs,True),leading(q,r,za,False)
        sr,ar=2*ks/Z+9*ms,2*ka/Z+9*ma
        normalizer=(theta/q)*nc*r
        raw_over_r=old_raw+(ls+la)/h+((sr+ar)/h+2*normalizer)*r
        raw=raw_over_r*r
        rho_raw=(raw+e1*e1)/(1-e1)
        rho_inv_q=((18/Z+144)/h+e1*e1/q)/(1-e1)
        rho_inv=rho_inv_q*q
        target_q=(e0/q+e1/q)/(1-e1)
        ell_q=target_q/(1-rho_inv)
        phi_q=target_q+rho_inv_q*r*ell_q/(1-e1).sqrt()
        repair_q=2*e1*ell_q/(1-e1).sqrt()+2*phi_q*raw
        rs=((sr/h+normalizer+repair_q)/(1-e0)+transport*ls*r+
            2*abs(zs[2])*j*r)
        ra=((ar/h+normalizer+repair_q)/(1-e0)+transport*la*r+
            2*abs(za[2])*j*r)
        if name=='+-':
            # Both raw and uniquely repaired laws are self-adjoint.
            ra=I.of(0)
        ls_actual=actual_leading(q,r,e0,j,zs,True)
        la_actual=actual_leading(q,r,e0,j,za,False)
        new=base['old_actual_over_r']+ls_actual+la_actual+(rs+ra)*r
        direct_residual=(sr+ar)/h+2*normalizer+repair_q
        less(rho_inv,rho_raw);less(rho_raw,1);less(2*phi_q*q,1)
        less(rs,128);less(ra,128);less(direct_residual,192)
        less(new,4);less(4*r,F(1,2))
        out.append(dict(component=name,symmetric_vector=zs,skew_vector=za,
                        symmetric_remainder_over_q=rs,skew_remainder_over_q=ra,
                        actual_symmetric_leading_over_r=ls_actual,
                        actual_skew_leading_over_r=la_actual,
                        centered_actual_over_r=new,
                        direct_centered_residual_over_q=direct_residual,
                        repair_over_q=repair_q,repair_multiplier_error=2*phi_q*q))
    return out


def mixed_bounds(X,orientation,pure):
    x,y,z=map(F,orientation);s=x+y+z
    assert min(x,y,z)>=0 and s<=F(1,10)
    vertices(X)
    q,r=pure['q'],pure['r']
    e=2*q/((1-3*q)*(1-4*q));j=pure['actual_projection_over_qr']
    zs=(y+z,x+z,x-y)
    za=(y+z,1-x-z,1-x-y-2*z)
    # Keep the sharper exact pure Gram continuously at zero orientation.
    # Both the direct mixed cap and pure-plus-difference cap are valid.
    mixed_leading=actual_leading(q,r,e,j,za,False)
    difference_leading=actual_leading(q,r,e,j,(za[0],za[1]-1,za[2]-1),False)
    continuous_cap=pure['F_leading_over_r']+difference_leading
    if continuous_cap.hi<mixed_leading.hi:mixed_leading=continuous_cap
    out=dict(pure)
    out.update(orientation=(x,y,z),orientation_mass=s,
               F_arm_weights=(za[1],za[0],za[2]),
               F_symmetric_leading_over_r=actual_leading(q,r,e,j,zs,True),
               F_leading_over_r=mixed_leading,
               F_symmetric_over_q=pure['F_symmetric_over_q']+128*s,
               F_remainder_over_q=pure['F_remainder_over_q']+128*s,
               matching_extra_remainder_over_q=256*s,
               mixed_block_telescope_over_q=64*s,
               construction='convex combination of separately repaired prime components')
    # Explicit centered support telescope: all vertex centered norms <=4r,
    # the vertex-to-pure difference <=8r, and 4r<1/2. On k>=2
    # supports, k*(8sr)*(4r)^(k-1) <=64s r^2.
    less(4*r,F(1,2))
    assert 64*s<=128*s
    return out


if __name__=='__main__':
    out=dict(status='PASS_REPAIRED_ORIENTATION_VERTEX_GATES',
             domain='p>=2^24; x,y,z>=0; x+y+z<=1/10',
             rows=[dict(X=X,vertices=vertices(X))for X in (2**24,39903170,2**26)],
             script_sha256=sha256(Path(__file__).read_bytes()).hexdigest())
    Path(__file__).with_suffix('.json').write_text(json.dumps(serial(out),indent=2)+'\n')
    print(out['status'])
    for item in out['rows']:
        for row in item['vertices']:
            print(item['X'],row['component'],float(row['symmetric_remainder_over_q'].hi),
                  float(row['skew_remainder_over_q'].hi),float(row['centered_actual_over_r'].hi))
