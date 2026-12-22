#!/usr/bin/env python3
"""A physical-root interpolation for the unchanged positive pair-square law."""
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import argparse,importlib.util,json,sys
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2]
sys.path.insert(0,str(HERE))
from finite_pair_gap_chamber import inherited,root
sys.path.insert(0,str(HERE.parent/'local'))
import finite_collision_gap as collision
root=lru_cache(None)(root)


@lru_cache(None)
def inputs(p,t):
    old,_=inherited();retained=old.bound(p,t);d=retained['inputs'];q=F(1,p);r=d['r']
    a=d['a_norm'];amin=d['a_lower'];ai=d['a_upper'];da=d['a_minus_one_l2']
    co=old.old.certify(p);c=co['rectangular']['other_singular_upper']
    angle=da/amin;rho=q*(F(4,1-q)+2*q);M=(256*ai).sqrt()
    alpha=F(2,3)*rho*a*a;b0=rho*M*(2*a+c)/3
    bs=rho*M/3*((2*a+c)**2+(a+2*ai*c/amin)**2).sqrt()
    gamma=rho*M*M;EL=d['linear_soft'];ell0=d['linear_rank_coefficient']
    bL=EL+r*angle/3+angle*(ell0*r+EL)
    dL=EL+r*angle*angle/3+q*r*c*c
    hL=ell0*r+EL*(1+angle)
    base=2*r*da*((30*d['frame']).sqrt()+2)+2*a*d['N']
    assert c.hi<amin.lo
    return dict(old=old,retained=retained,d=d,q=q,r=r,a=a,amin=amin,c=c,
        alpha=alpha,b0=b0,bs=bs,gamma=gamma,bL=bL,dL=dL,hL=hL,base=base,
        old_collision=co['collision'],physical_old=collision.prices(p)['full_negative_over_r'])


def candidate(p,t,tau):
    x=inputs(p,t);d=x['d'];q=x['q'];r=x['r'];c=x['c'];a=x['a'];amin=x['amin']
    sp=tau+t*t+2*t*q*r;sm=tau+t*t*(1-4*q)
    hcross=2*t*x['hL']+t*t*x['b0']
    D=sp*c*c+2*t*x['dL']+t*t*x['gamma']+hcross*hcross/(sm*amin*amin)
    B=2*t*x['bL']+t*t*x['bs'];D0,B0=F((D/r).hi),F((B/r).hi)
    candidates=[]
    for lam in map(F,('1/8','1/4','1/2','3/4','1','3/2','2','3','4','6','8','10','12','14','15')):
        k=2*t/lam
        if k>sm:continue
        G=(sp-k)*a*c+k*(root(lam)*r*d['frame']+x['base'])
        G+=2*t*d['linear_parts']['rank_rank']+F(4,3)*t*r*c*c+t*t*x['alpha']
        G0=F((G/r).hi)
        if G0<=D0:continue
        candidates.append((G0+B0*B0/(G0-D0),lam,G0))
    if not candidates:return None
    soft,lam,G0=min(candidates);h=d['h'];score=d['score_bound'];spike=d['spike_mass']
    deletions=(tau+2*t*score+t*t*score*score)*x['old_collision']
    deletions+=(2*t/(h*r)+t*t/(h*q))*spike
    second=(soft/h+deletions/r)/(1-d['old_normalizer_error'])
    first=(1-tau)*x['physical_old'];z=x['retained']['normalizer_lower']
    full=(first+second)/z
    return dict(full=full,tau=tau,Lambda=lam,first=first,second=second,
        G_over_r=G0,R_over_r=D0,cross_over_r=B0,soft=soft,
        positive_block_lower=sm*amin*amin,weighted_collision=deletions)


def bound(p,parameter=F(1)):
    p=int(p);t=F(parameter);assert p>=2**30 and 0<t<=1
    taus={F(1,k)for k in(1,2,4,8,16,32,64,128,256)}
    taus.update(min(F(1),t*k)for k in map(F,('1/16','1/8','1/4','1/2','1','2','4','8')))
    candidates=[v for tau in sorted(taus)if(v:=candidate(p,t,tau))is not None]
    chosen=min(candidates,key=lambda v:v['full'].hi)
    x=inputs(p,t);old=x['retained'];full=chosen['full']
    if old['full_negative_over_r'].hi<full.hi:
        full=old['full_negative_over_r']
    assert (full*x['r']).lt(1)
    out={k:old[k]for k in('p','parameter','normalizer_lower','centered_norm',
        'positive_B','single_variance','marginal_l2','range_multiplier','old_negative')}
    out.update(status='PROVED_PHYSICAL_PAIR_INTERPOLATION',full_negative_over_r=full,
        interpolation=chosen,physical_unchanged_negative=x['physical_old'],
        retained_negative_over_r=old['full_negative_over_r'],
        scope='Same positive individual-square law and fixed halves; improved negative price only.')
    return out


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--points',type=int,nargs='*',default=[2**k for k in(30,31,32,34,36,40)])
    ap.add_argument('--parameters',nargs='*',default=['1/16','1/8','1/4','1/2','3/4','1'])
    ap.add_argument('--output',type=Path,required=True);ap.add_argument('--work',type=Path)
    args=ap.parse_args();rows=[]
    for p in args.points:
        for t in args.parameters:
            row=bound(p,F(t));rows.append(row)
            print(p,t,str(row['interpolation']['tau']),float(row['full_negative_over_r'].hi),flush=True)
    old,work=inherited()
    paths=[Path(__file__),HERE/'PHYSICAL_PAIR_INTERPOLATION.md',
        HERE/'finite_pair_gap_chamber.py',HERE/'FINITE_PAIR_GAP_CHAMBER.md',
        Path(collision.__file__),HERE.parent/'local/FINITE_COLLISION_GAP.md',
        collision.SOURCE,Path(old.__file__)]
    out=dict(status='PROVED_PHYSICAL_PAIR_INTERPOLATION',rows=old.rect.base.V.B.to_jsonable(rows),
        source_sha256={str(p.relative_to(ROOT)):sha256(p.read_bytes()).hexdigest()for p in paths})
    args.output.write_text(json.dumps(out,indent=2)+'\n')


if __name__=='__main__':main()
