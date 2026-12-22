#!/usr/bin/env python3
"""Fresh finite chamber ledger for the unchanged individual pair-square law."""
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import argparse,importlib.util,json,sys
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2]


@lru_cache(None)
def inherited():
    sys.path.insert(0,str(ROOT/'research/continuation_2026_10_24/upper_arithmetic'))
    import native_layout
    work=native_layout.activate()
    path=ROOT/'research/further_2026_10_25/envelopes/finite_l20_average_square.py'
    spec=importlib.util.spec_from_file_location('pair_gap_retained_chamber',path)
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
    # This is the legacy provider's explicitly supported historical input,
    # not a mathematical mutation or a change to a frozen source file.
    module.rect.base.V.WORK=work
    module.initialize()
    return module,work


def root(lam):
    lam=F(lam);lo,hi=F(5),F(6)
    for _ in range(100):
        x=(lo+hi)/2
        if 3*x**3+lam*x*x-90*x-26*lam>=0:hi=x
        else:lo=x
    return hi


def bound(p,parameter=F(1)):
    t=F(parameter);assert p>=2**30 and 0<=t<=1
    old,_=inherited();I=old.I
    retained=old.bound(p,t);d=retained['inputs']
    q=F(1,p);r=d['r'];h=d['h'];a2=d['a_norm'];amin=d['a_lower']
    ai=d['a_upper'];da=d['a_minus_one_l2'];N=d['N'];frame=d['frame']
    EL=d['linear_soft'];ell0=d['linear_rank_coefficient']
    old_record=old.old.certify(p)
    delta=da/amin;c=old_record['rectangular']['other_singular_upper']
    sp=1+t*t+2*t*q*r;sm=1+t*t*(1-4*q)
    rho=q*(F(4,1-q)+2*q);M=(256*ai).sqrt()
    alpha=F(2,3)*rho*a2*a2
    b0=rho*M*(2*a2+c)/3
    bs=rho*M/3*((2*a2+c)**2+(a2+2*ai*c/amin)**2).sqrt()
    gam=rho*M*M
    ell=ell0*r+EL
    bl=EL+r*delta/3+delta*ell
    dl=EL+r*delta*delta/3+q*r*c*c
    hl=ell0*r+EL*(1+delta)
    principal_cross=2*t*hl+t*t*b0
    base_pp=2*r*da*(I.of(30).sqrt()*frame.sqrt()+2)+2*a2*N
    rank=d['linear_parts']['rank_rank']
    D=sp*c*c+2*t*dl+t*t*gam+principal_cross**2/(sm*amin*amin)
    B=2*t*bl+t*t*bs
    D0,B0=(F((x/r).hi)for x in(D,B))
    assert c.hi<amin.lo
    candidates=[]
    for strength in map(F,('1/8','1/4','1/2','3/4','1','3/2','2','3','4','6','8','10','12','14','15')):
        portion=2*t/strength
        if portion>sm:continue
        G=(sp-portion)*a2*c+portion*(root(strength)*r*frame+base_pp)
        G+=2*t*rank+F(4,3)*t*r*c*c+t*t*alpha
        G0=F((G/r).hi)
        assert G0>D0
        soft=G0+B0*B0/(G0-D0)
        candidates.append((soft,strength,G0))
    assert candidates
    soft_coefficient,strength,G0=min(candidates)
    score=d['score_bound'];spike=d['spike_mass']
    collision=old_record['collision']
    weighted_collision=(1+2*t*score+t*t*score*score)*collision
    weighted_collision+=(2*t/(h*r)+t*t/(h*q))*spike
    eps=d['old_normalizer_error'];z=retained['normalizer_lower']
    full=(soft_coefficient/h+weighted_collision/r)/((1-eps)*z)
    old_full=retained['full_negative_over_r']
    chosen=min((old_full,full),key=lambda z:z.hi)
    assert (chosen*r).lt(1)
    # Positive, variance, and pointwise-range prices are deliberately
    # retained from the SAME law and SAME parameter.
    out={k:retained[k]for k in('p','parameter','normalizer_lower','centered_norm',
        'positive_B','single_variance','marginal_l2','range_multiplier','old_negative')}
    out.update(status='PROVED_FINITE_PAIR_GAP_CHAMBER',
        full_negative_over_r=chosen,gap_full_negative_over_r=full,
        retained_negative_over_r=old_full,gains_old=chosen.lt(d['old_negative']),
        using_gap=full.hi<old_full.hi,
        blocks=dict(G_over_r=G0,R_over_r=D0,cross_over_r=B0,split_strength=strength,
            soft_coefficient=soft_coefficient,positive_block_lower=sm*amin*amin,
            square_alpha=alpha,square_cross=bs,square_R=gam,
            linear_cross=bl,linear_R=dl,positive_cross=principal_cross,
            base_PP=base_pp,weighted_collision=weighted_collision),
        retained_inputs=d,scope='Same positive individual-square law; full fixed chamber lower order. Layer/native/restoration selection remains separate.')
    return out


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--output',type=Path,required=True)
    ap.add_argument('--points',nargs='*',type=int,default=[2**k for k in(30,31,32,33,34,35,36,40,45)])
    ap.add_argument('--parameters',nargs='*',default=['1/4','1/2','3/4','1'])
    ap.add_argument('--work',type=Path)
    args=ap.parse_args()
    rows=[]
    for p in args.points:
        for t in args.parameters:
            row=bound(p,F(t));rows.append(row)
            print(p,t,float(row['full_negative_over_r'].hi),row['using_gap'],flush=True)
    old,work=inherited()
    paths=[Path(__file__),HERE/'FINITE_PAIR_GAP_CHAMBER.md',HERE/'RECTANGULAR_RESIDUAL_GAP.md',
        Path(old.__file__),Path(old.old.__file__),Path(old.rect.__file__),
        ROOT/'research/further_2026_10_25/envelopes/FINITE_L20_AVERAGE_SQUARE.md',
        ROOT/'research/advance_2026_10_24/local/l20_rectangular_gap.py']
    external=work/'research/frontier_2026_10_17/root/middle12_grid.json'
    result=dict(status='PROVED_FINITE_PAIR_GAP_CHAMBER',
        rows=old.rect.base.V.B.to_jsonable(rows),
        source_sha256={str(p.relative_to(ROOT)):sha256(p.read_bytes()).hexdigest()for p in paths},
        historical_input_sha256={str(external.relative_to(work)):sha256(external.read_bytes()).hexdigest()})
    args.output.write_text(json.dumps(result,indent=2)+'\n')


if __name__=='__main__':main()
