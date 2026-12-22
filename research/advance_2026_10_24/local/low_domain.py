#!/usr/bin/env python3
"""Explicit local formulas on the separately audited p>=2^20 domain.

This is a new domain provider.  It does not invoke frozen pure-F price
functions below their declared domain.  The formulas are restated here;
all positivity, contraction, tensor-support, and scalar-gap gates remain.
See LOW_DOMAIN_AUDIT.md for the analytic domain extension.
"""
from fractions import Fraction as F
from pathlib import Path
from math import isqrt,ceil
import argparse,hashlib,json,sys
sys.dont_write_bytecode=True
from signed_law import I,less,serial,up,upper,log_lower_integer,actual_leading,matching
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
MINIMUM=2**20
base=J=None


def _l20():
    """Keep exact local/envelope pricing independent of numpy/sympy."""
    global base,J,rectangular_nonstar
    if base is None:
        import l20_full_star as provider
        from l20_rectangular import rectangular_nonstar as nonstar
        base=provider;J=provider.I;rectangular_nonstar=nonstar


def initialize():
    _l20()
    return base.initialize()


def e_bounds(X):
    assert X>=MINIMUM
    q,r=I.of(F(1,X)),I.of(F(1,isqrt(X)))
    Z=(1-q)*(1-2*q)
    ms=((1+I.of(2).sqrt())/(1-9*q)+7*q/(Z*(1-9*q)*(1-2*q)))/(1-q)
    es=((2+4*q*q/(1-2*q)**2)/((1-q)*(1-3*q))).sqrt()
    se=ms*r+2*q*es/(1-2*q)+q*r/((1-q)*(1-2*q))+18*q*r/((1-q)*(1-9*q))
    ae=(1+2*q)/((1-q)*(1-2*q))
    old=3*q/(1-3*q)
    newsym=3/(1-3*q)+ms+2*r*es/(1-2*q)+q/((1-q)*(1-2*q))+18*q/((1-q)*(1-9*q))
    ke=3*r/(1-3*q)+se+ae
    erem4=2*newsym*ae
    less(4/((1-q)*(1-2*q)),erem4)
    less(ke**3,erem4)
    # The assigned symmetric cap has scale se*r. On two supports the
    # old operator is self-adjoint and its old tensor cancels exactly.
    old_over_r=3*r/(1-3*q)
    symmetric_two=2*old_over_r*se+se*se+ae*ae
    symmetric_many=old_over_r**3*r+ke**3*r
    # A fixed lower coefficient2 is below se(p)/sqrt(1/p) for every p;
    # this avoids dividing by a rounded-up endpoint square root.
    less(symmetric_two,2);less(symmetric_many,2)
    less(erem4*r*r,1)
    less(ke*r,1);less(old,1)
    return dict(X=X,q=q,r=r,E_arm_over_r=I.of(1),
                E_symmetric_over_r=se,E_full_skew_over_r=ae,
                E_leading_over_r=1/(1-q),E_remainder_over_qr=erem4,
                E_new_centered_over_r=ke,E_two_support_symmetric_over_q=symmetric_two,
                E_three_support_symmetric_over_q=symmetric_many)

def signed_bounds(X,t=F(1,4)):
    t=F(t)
    assert X>=MINIMUM and 0<=t<=1
    q,r=I.of(F(1,X)),I.of(F(1,isqrt(X)))
    Z=(1-q)*(1-2*q);h=1-14*q
    e=2*q/((1-3*q)*(1-4*q))
    A=r*(1+q).sqrt()/(1-q)
    B=q/(1-q)*(1+4*q/(1-4*q)**2).sqrt()
    j=(2/(1-B)).sqrt()*(r/(1-q)+2*q/((1-q)*(1-4*q)))
    # Common actual feature frame (V0,V1,V2,W/r), before pure-pair
    # projection.  Each term is a positive monotone majorant.
    W0=q*r*(1+4*q)/((1-q)*(1-4*q))
    W12=q*r/(1-q)+2*q*q/((1-q)*(1-4*q))
    frame=1+A+2*B+W0+2*W12
    root3=I.of(3).sqrt()
    # Every positive component has raw row/column defect <=10q.
    # These exact positive estimates include the strict query collision.
    d=t-1
    row=(2-3*d)+2*(1+(2-3*d)*q)/(1-2*q)+(1-d)*(1+2*q/(1-q))
    col=(1-4*d)+2*(1+(1-4*d)*q)/(1-2*q)+(1+q)/(1-2*q)
    less(row,10);less(col,10)
    eta=10*q;hn=1-eta
    defect=(2*eta+(1+eta)*e)/(hn*(1-e))
    completion=2*defect
    query=r*(1+q).sqrt()/(1-q)
    transport=(2*e+e*e)/(1-e)**2
    constant=e*e/(1-e)**2
    # The component raw remainders: 9 nonstar coefficients at most,
    # plus the one removed query collision. Its soft constant is <=1+2q.
    component_raw=(18/Z+3)/(1-e)+(1+2*q)*constant/q
    component_norm=root3*frame+(component_raw+(transport/q)*root3*frame*r)*r
    # Normalizing each positive component separately, then repairing by
    # (R+Gamma+2M J)/(1+2M), alters its unnormalized centered operator by
    # the following coefficient times q.  Dropping 1+2M only enlarges it.
    normalizing=(eta/q)/hn*component_norm*r
    component_centered=component_norm/hn
    positive_repair=(completion/q)*(component_centered*r+2*query)
    component_change=normalizing+positive_repair
    component_remainder=(component_raw+(transport/q)*root3*frame*r+
                         component_change)
    positive_centered=root3*frame+component_remainder*r
    # The signed raw polynomial is summed BEFORE bounding its nonstars.
    # Their L1 coefficient is 9-6t; the strict-query collision is <=9q/4.
    collision=F(9,4) if t==0 or t>=F(2,X-1) else F(3)
    signed_raw=((18-12*t)/Z+collision)/(1-e)+(1+2*q)*constant/q
    new_leading=I.of(3+2*t*t).sqrt()
    signed_remainder=(signed_raw+(transport/q)*new_leading*frame*r+
                      (1+t)*component_change)
    old_remainder=((2/Z+17)/(1-e)+constant/q+
                   (14+transport/q)*frame*r)/h
    difference_remainder=old_remainder+signed_remainder
    projection=2*(1-t)*j*r
    leading=actual_leading(q,r,e,j,(t,1,1-t),False)
    symmetric=difference_remainder
    remainder=difference_remainder+projection
    old_centered=frame+old_remainder*r
    # All exact supports of size >=2; each component fixes constants.
    higher=old_centered**2+(1+t)*positive_centered**2
    less(positive_centered*r,1);less(old_centered*r,1)
    if higher.hi>symmetric.hi:symmetric=I.of(higher.hi)
    if higher.hi>remainder.hi:remainder=I.of(higher.hi)
    kappa=(4-2*t+2*t*t+2*I.of(1+t*t).sqrt()).sqrt()
    gram=kappa*frame+(old_remainder+signed_remainder)*r
    less(higher*r,gram)
    return dict(X=X,t=t,q=q,r=r,actual_frame=frame,
                component_row_over_q=row,component_column_over_q=col,
                component_marginal_defect=defect,
                component_positive_completion=completion,
                component_centered_over_r=positive_centered,
                component_change_over_q=component_change,
                signed_raw_remainder_over_q=signed_raw,
                signed_new_remainder_over_q=signed_remainder,
                old_remainder_over_q=old_remainder,
                F_symmetric_over_q=symmetric,F_leading_over_r=leading,
                F_remainder_over_q=remainder,F_arm_over_r=I.of(1),
                F_arm_weights=(F(1),t,1-t),
                F_higher_support_over_q=higher,
                matching_ideal=kappa,matching_actual=gram,
                whole_block_total_variation=1+t,
                construction='signed mixture of three positive product laws')

def sharp_bounds(X,t=F(1,4)):
    t=F(t);m=1-t
    out=dict(signed_bounds(X,t))
    q,r=out['q'],out['r'];Z=(1-q)*(1-2*q);h=1-14*q
    e=2*q/((1-3*q)*(1-4*q));frame=out['actual_frame']
    transport=(2*e+e*e)/(1-e)**2;constant=e*e/(1-e)**2
    a=(r+q)/(1-q);b=q*(1+r)/((1-q)*(1-2*q))
    gamma5=1+2*a+2*b
    collision_uniform=F(56119,10000)*gamma5+(2/Z)*(12*r+q)+288*q/(1-q)
    collision_actual=(collision_uniform/(1-e)+
        17*(2*e/((1-e)*(1-e).sqrt())+e*e/(1-e)**2))
    old_raw_remainder=2/(Z*(1-e))+collision_actual+constant/q+(transport/q)*frame*r
    old_raw_centered=frame+old_raw_remainder*r
    old_normalization=14/h*old_raw_centered*r
    old_remainder=old_raw_remainder+old_normalization
    collision=F(9,4)if t==0 or t>=F(2,X-1)else F(3)
    s2=1+t*t+m*m
    symmetric=((2*s2/Z+collision)/(1-e)+collision_actual+
               (1+t)*out['component_change_over_q']+old_normalization)
    pair=q/(1-q)*(1+4*q/(1-4*q)**2).sqrt()
    j=(2/(1-pair)).sqrt()*(r/(1-q)+2*q/((1-q)*(1-4*q)))
    skew=((2*I.of(1+m*m).sqrt()/Z+collision)/(1-e)+
          (transport/q)*I.of(s2).sqrt()*frame*r+
          (1+t)*out['component_change_over_q']+2*m*j*r)
    higher=(frame+old_remainder*r)**2+(1+t)*out['component_centered_over_r']**2
    prime_skew=skew
    symmetric=I.of(max(symmetric.hi,higher.hi))
    skew=I.of(max(skew.hi,higher.hi))
    gram=out['matching_ideal']*frame+(old_remainder+out['signed_new_remainder_over_q'])*r
    less(higher*r,gram)
    out.update(F_symmetric_over_q=symmetric,F_remainder_over_q=skew,
               F_prime_remainder_over_q=prime_skew,
               F_higher_support_over_q=higher,
               old_collision_uniform_centered_over_q=collision_uniform,
               old_collision_actual_centered_over_q=collision_actual,
               old_remainder_over_q=old_remainder,
               matching_actual=gram,
               sharpening='separate symmetric/skew rectangular stars and five-feature old collision')
    return out

def feature_bounds(Q):
    assert Q>=MINIMUM
    q=I.of(F(1,Q));r=q.sqrt()
    e=2*q/((1-3*q)*(1-4*q))
    A=r*(1+q).sqrt()/(1-q)
    B=q/(1-q)*(1+4*q/((1-4*q)*(1-4*q))).sqrt()
    C=q/(1-3*q)+2*q*q/((1-3*q)*(1-6*q))+2*q*r/((1-6*q)*(1-2*q))
    D=(r+q+4*q*q/(1-4*q))/(1-6*q)
    # Coarse away-from-X2 and opposite-pair bounds are used only on
    # supports of at least two primes.  Their 2 E O bound is < q.
    E=(2*q*(1+A)/(1-3*q)+e)/(1-e).sqrt()
    O=((r*(1+q).sqrt()+2*q)/(1-3*q)+e)/(1-e).sqrt()
    less(O,F(1,2));less(2*(E/q)*O,1)
    rows=[A+B+C,2*B,A+B+C,C+D,C+D]
    row_cap=max(v.hi for v in rows)
    # Positive graph has a symmetric 3x3 Perron block
    # [A,C,sqrt(2)B; C,D,0; sqrt(2)B,0,0]. A Schur complement avoids
    # approximate eigenvalues.  All entries are rounded upward first.
    au,bu,cu,du=map(upper,(A,B,C,D))
    lo=max(au,du);hi=row_cap
    def gate(x):
        return x>du and x>0 and x-au-cu*cu/(x-du)-2*bu*bu/x>=0
    assert gate(hi)
    for _ in range(100):
        m=(lo+hi)/2
        if gate(m):hi=m
        else:lo=m
    graph_cap=upper(hi)
    assert gate(graph_cap)
    rho_pair=upper(B)
    gamma_E=1+F(1,Q-1)
    return dict(Q=Q,A=A,B=B,C=C,D=D,
                higher_support_gate=2*(E/q)*O,
                rho_pair=rho_pair,
                eta_pair=2*rho_pair/(1-rho_pair*rho_pair),
                Gamma_F_rows=1+upper(row_cap),Gamma_F=1+graph_cap,
                Gamma_E=gamma_E,raw_F_arm=F(1),raw_E_arm=F(1))

def old_negative(X,length):
    length=F(length)
    assert X>=MINIMUM and 0<=length<=F(78125,108)
    b=sharp_bounds(X,F(0));q,r=b['q'],b['r']
    quotient=length/log_lower_integer(X)
    n=quotient.numerator//quotient.denominator
    e=2*q/((1-3*q)*(1-4*q));less(n*e,1)
    eo=b['old_remainder_over_q'];assert eo.lo>1
    prime_coefficient=1+(eo-1)*r
    less(prime_coefficient*r,1)
    density=1/(1-n*e)
    return dict(X=X,length=length,count=n,old_remainder_over_q=eo,
                prime_negative_over_r=prime_coefficient,density=density,
                induced_block_negative_over_r=density*prime_coefficient)

def folded_bounds(X):
    assert X>=MINIMUM
    q=F(1,X);r=1/I.of(X).sqrt()
    sharp=(1+4*q/(1+q))/(1-3*q)+q*r/((1-3*q)*(1-2*q))
    alpha=(1+3*r)/(1-3*q);beta=I.of(1/(1-2*q))
    less(alpha*alpha*r+beta*beta*q*r,sharp)
    prime_symmetric=I.of(1/(1-2*q))
    pair_symmetric=((1+r)**2+4*q)/(1-3*q)**2+q/(1-2*q)**2
    higher=alpha**3*r+beta**3*q*q
    less(higher,1);less(prime_symmetric,pair_symmetric)
    less(4*q+2*r*(1-2*q)/(1+q),1)
    old=alpha+r/(1-2*q)
    less(sharp,old)
    return dict(X=X,sharp_coefficient=sharp,symmetric_coefficient=pair_symmetric,
                prime_symmetric_coefficient=prime_symmetric,
                old_sharp_coefficient=old,sharp_improvement=old-sharp,
                higher_support_sharp_gate=True,higher_support_symmetric_gate=True)

def compressed_star_bound(p):
    _l20()
    assert p>=MINIMUM
    q=F(1,p);r=1/J.of(p).sqrt();theta=(1-q)*(1-3*q)*(1-7*q)
    M5=(1-q)*(q*q+2*q*r)
    quartic=(M5+8*q*q+33*q**3+25*q**4)/theta
    m=2*q+quartic
    # The aggregate core feature has Gram (15+14m-variance)/(15(1-q)).
    gz=(1+F(14,15)*m)/(1-q)
    rho=J.of((12+8*r)*q*q)/((1-4*q)*(1-5*q))
    vz=4*J.of(F(2,15)).sqrt()*q*r*(1+m)/((1-4*q)*(1-q))
    vw=2*J.of(2).sqrt()*q/(1-q)
    ve=J.of(2).sqrt()*q*r/(1-q)
    zw=2*r*(1+m)/(J.of(15).sqrt()*(1-q))
    ze=gz.sqrt()*rho;we=rho
    leading=J.of(30).sqrt()
    # |M4|=diag(sqrt30,sqrt30,2,2) dominates both signs of M4.
    # Its top diagonal block is <=a, lower <=d, cross squared norm<=b2.
    a=leading*(gz+vz);d=2*(1+we)
    b2=2*leading*(vw*vw+ve*ve+zw*zw+ze*ze)
    gap=leading-d
    assert gap.lo>0
    cap=a+b2/gap
    return dict(q=q,r=r,quartic_mean_bound=quartic,core_mean_error_bound=m,
                z_diagonal=gz,conditional_core_e_bound=rho,
                off_diagonal=dict(vz=vz,vw=vw,ve=ve,zw=zw,ze=ze,we=we),
                upper_block=a,lower_block=d,cross_squared=b2,gap_lower=gap,
                star_norm_over_r=cap,
                uniform_coefficient_over_q=(cap-leading)/q)

def rectangular_bound(p):
    compressed=compressed_star_bound(p)
    q=F(1,p);r=compressed['r'];m=compressed['core_mean_error_bound']
    eta=2*q+11*r
    # a(core)=(kappa^2-16q kappa)/(1-q); discard the negative cubic term
    # in E[a^2] and use E(kappa-1)<=m, |kappa-1|<=eta.
    fourth=1+4*m+(6+4*eta+eta*eta)*eta*eta
    second=1+2*m+eta*eta
    principal=(fourth+256*q*q*second).sqrt()/(1-q)
    ns=rectangular_nonstar(p)
    centered=compressed['star_norm_over_r']*r+ns['raw']
    assert centered.lt(1)and principal.lo>=1
    half_probability=J.of((1-4*q)*(1-5*q)/(1-q))
    cap=principal*centered/half_probability
    return dict(compressed_frame=compressed,nonstar=ns,
                cyclic_extension_pointwise_error=eta,
                principal_singular_upper=principal,other_singular_upper=centered,
                independent_to_actual_half_probability=half_probability,
                raw_negative_and_nontrivial_norm=cap)

def gap_bound(p):
    old=rectangular_bound(p);compressed=old['compressed_frame']
    q=F(1,p);r=compressed['r'];m=compressed['core_mean_error_bound']
    eta=old['cyclic_extension_pointwise_error'];N=old['nonstar']['raw']
    gv=J.of((1-2*q)/(1-q));gz=compressed['z_diagonal']
    # kappa=16*n*q.  At n=0 the factor vanishes, and at n>=1
    # 0<=kappa-16q<=kappa<=16.  Hence the weighted moment is
    # bounded by E[16*kappa^3-kappa^4], with no linear-q charge.
    moment=15+44*m+(42+12*eta)*eta*eta
    top_squared=2*q*moment/((1-q)**2*(1-2*q));top=top_squared.sqrt()
    root30=J.of(30).sqrt()
    error=root30*r*(eta+15*q)*gz.sqrt()/((1-q)*gv.sqrt())
    onto_w=root30*r*compressed['off_diagonal']['zw']/gv.sqrt()+error
    lower=2*r+N
    cross=2*r*onto_w+top*N
    gap=30*q-lower*lower
    assert gap.lo>0 and top_squared.lo>=30*q
    centered=(top_squared+cross*cross/gap).sqrt()
    assert centered.lt(old['other_singular_upper'])and centered.lt(1)
    improved=old['principal_singular_upper']*centered/old['independent_to_actual_half_probability']
    old.update(other_singular_upper=centered,raw_negative_and_nontrivial_norm=improved,
               pair_domain_gap=dict(singleton_gram=gv,weighted_cyclic_moment=moment,
                   top_squared=top_squared,top_bound=top,multiplicative_error=error,
                   top_onto_w=onto_w,complement_bound=lower,cross_gram=cross,
                   squared_gap_lower=gap,centered_over_r=centered/r,
                   centered_excess_over_r3=(centered/r-root30)/q))
    return old


def l20_row(p):
    _l20()
    assert p>=MINIMUM
    co=base.retained.components('L20',p);rect=gap_bound(p)
    r=rect['compressed_frame']['r']
    C=co['RZ']*(rect['raw_negative_and_nontrivial_norm']+co['collision'])
    H=co['RZ']*(co['nonstar']+co['collision']);chi=base.V.root_chi(p)
    assert C.lt(1)and H.lt(1)
    g_interval=C/r;g=F(ceil(F(g_interval.hi)*10**12),10**12)
    positive=p*chi/(1-H)
    return dict(prime_class=3,p0=p,clean_g=g,positive_B=positive,
                rectangular=rect,raw_centered=C,invariant_centered_bound=H,
                constant_coupling_squared=chi,g_interval=g_interval,
                retained_nonstar=co['nonstar'],collision=co['collision'],
                epsZ=co['epsZ'],RZ=co['RZ'],variant='low_domain_rectangular_pair_gap',
                tests=[dict(exact_singleton_action=True,scalar_weighted_gram=True,
                            pair_domain_gap=True,retained_collision=True,
                            actual_domain_minimum=MINIMUM)])


def raw_ledgers(source,t=F(3,10)):
    """Fresh signed-F and E formulas; no below-domain pure-law call."""
    t=F(t);output=[]
    totals={k:F(0)for k in ('GF','GE','BF','BE','RF','RE','LF','LE','SF','SE',
                          'other_s','other_a','matching_increment','old_F','old_E','old_SF')}
    for row in source['middle']['pieces']:
        X=int(row['X']);assert X>=MINIMUM
        loc=row['local'];w={k:F(v)for k,v in loc['weights'].items()}
        assert tuple(map(F,loc['F']['weights']))==tuple(map(F,('0.5803723','0.2409463','0.1786814','0')))
        i2,i3,i4=map(upper,row['degree_charges']);assert min(i2,i3,i4)>=0
        bnd=sharp_bounds(X,t);eb=e_bounds(X)
        dm=matching(X,F(loc.get('length',source['middle']['length'])),loc['F']['weights'],t,bnd)
        vals=dict(LF=up(2*w['D']*upper(bnd['F_leading_over_r'])*i2),
                  RF=up(2*w['D']*upper(bnd['F_remainder_over_q'])*i3),
                  BF=up(2*w['D']*i2),SF=up(2*w['D']*upper(bnd['F_symmetric_over_q'])*i3),
                  GE=2*up(w['S']*upper(eb['E_full_skew_over_r'])*i2),
                  BE=up(2*w['S']*i2),LE=up(2*w['S']*upper(eb['E_leading_over_r'])*i2),
                  RE=up(2*w['S']*upper(eb['E_remainder_over_qr'])*i4),
                  SE=up(2*w['S']*upper(eb['E_symmetric_over_r'])*i2),
                  other_s=up(upper(loc['S3'])*i3+upper(loc['S4'])*i4),
                  other_a=up(upper(loc['A3'])*i3),
                  old_F=2*up(w['D']*upper(loc['F']['skew_coefficient'])*i2),
                  old_E=2*up(w['S']*upper(loc['E']['skew_coefficient'])*i2),
                  old_SF=up(2*w['D']*upper(loc['F']['symmetric_coefficient'])*i2),
                  matching_increment=up(2*w['D']*upper(dm['average'])*i2))
        vals['GF']=vals['LF']+vals['RF']
        assert vals['LF']>=vals['BF'] and vals['GE']>=vals['BE']
        for k,v in vals.items():totals[k]+=v
        output.append(dict(X=X,prices={k:str(v)for k,v in vals.items()},
                           bounds=serial(bnd),E_bounds=serial(eb),matching=serial(dm)))
    totals['S_middle']=totals['SF']+totals['SE']+totals['other_s']
    totals['A_middle']=totals['GF']+totals['GE']+totals['other_a']
    return dict(status='PASS_LOW_DOMAIN_SIGNED_LOCAL_GATES',domain_minimum=MINIMUM,
                exponent_basis=str(source.get('a',source['middle'].get('a','unspecified'))),
                minimum_piece_start=min(int(row['X'])for row in source['middle']['pieces']),
                signed_parameter=str(t),orientation=None,
                F_arm_weights=['1',str(t),str(1-t)],whole_block_total_variation=str(1+t),
                rows=output,totals={k:str(v)for k,v in totals.items()},
                scope='Fresh local formulas; source reference/other-record caps and global closing need separate native validation.')


# Explicit native-adapter names; the original high-cutoff APIs stay intact.
bounds=sharp_bounds
old_negative_bound=old_negative


if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--points',type=int,nargs='*');parser.add_argument('--t',default='3/10')
    parser.add_argument('--source',type=Path);args=parser.parse_args()
    if args.source:
        result=raw_ledgers(json.loads(args.source.read_text()),F(args.t))
    else:
        historical=initialize()
        points=args.points or sorted({2**k for k in range(20,25)}|{11863284}|
            {int(row['p0'])for row in json.loads((HERE/'l20_rectangular_gap.json').read_text())['rows']})
        rows=[];local=[]
        for p in points:
            row=l20_row(p);rows.append(row)
            local.append(serial(dict(X=p,F=sharp_bounds(p,F(args.t)),E=e_bounds(p),
                features=feature_bounds(p),old_negative=old_negative(p,F(78125,108)),folded=folded_bounds(p))))
            print(p,float(row['clean_g']),float(row['positive_B'].hi),flush=True)
        result=dict(status='PASS_LOW_DOMAIN_LOCAL_AND_L20_GATES',domain_minimum=MINIMUM,
                    rows=base.V.B.to_jsonable(rows),local=local,
                    native_grid_sha256=base.V.sha(historical))
    paths=(Path(__file__),HERE/'LOW_DOMAIN_AUDIT.md')
    result['source_sha256']={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest()
                            for p in paths if p.exists()}
    args.output.write_text(json.dumps(result,indent=2)+'\n')

