#!/usr/bin/env python3
"""Independent joint-histogram-density C2/G scalar retaining physical normalization.

The old chosen-E matching side is charged directly in T and mean_error,
not recovered by subtracting or adding an author's final result. The
frozen independent C2 assembler and its33-piece price audit stay intact.
"""
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt,prod
from functools import lru_cache
from pathlib import Path
from copy import deepcopy
import argparse
import importlib.util
import inspect
import json
import sys
import textwrap

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
spec=importlib.util.spec_from_file_location('independent_merge_price_source',
    HERE/'check_constant_merge_scalar_independently.py')
MERGE=importlib.util.module_from_spec(spec);sys.modules[spec.name]=MERGE
spec.loader.exec_module(MERGE)
BASE=MERGE.BASE
normalization_rows=[]
first_normalization={}
density_joint_audit={'evaluations':0}
upper_normalization_rows=[]
UPPER_NORMALIZATION=False
DENSITY_RESTORATION=True


def density_module_loader(name,path):
    module=BASE.load_module(name,path)
    if name!='constant_repair_frozen_independent':
        return module
    if UPPER_NORMALIZATION:
        old_upper=module.upper_prices
        def normalized_upper(record,a):
            adjusted=deepcopy(record)
            for row in adjusted['rows']:
                data=upper_normalization_factor(row)
                upper_normalization_rows.append(data)
                for polynomial in row['comparison'].values():
                    for degree in polynomial:
                        polynomial[degree]=str(data['factor']*F(polynomial[degree]))
            return old_upper(adjusted,a)
        module.upper_prices=normalized_upper
    if not DENSITY_RESTORATION:
        return module
    original=module.JointReview
    class L2JointReview(original):
        @lru_cache(maxsize=None)
        def joint(self,m):
            rows=[self.rows[i] for i in m]
            C=prod((self.caps[i] for i in m),start=module.I(1))
            h=prod((1+r['h'] for r in rows))-1
            chi=prod((1+r['chi'] for r in rows))-1
            M=prod((r['M'] for r in rows))
            raw=module.imax(0,1-h*(C-1))
            assert C.lo>=1 and M>=1 and chi>=0
            if raw.hi==0:
                ell=module.I(0)
            elif chi==0:
                ell=raw
            else:
                discriminant=chi*((1+chi)*C*C-raw*raw)
                quadratic=(raw-discriminant.sqrt())/(1+chi)
                ell=module.imax(0,raw/M,quadratic)
            density_joint_audit['evaluations']+=1
            return dict(C=C,ell=ell,eta=prod((1+r['eps'] for r in rows))-1,
                        F=max(r['kf'] for r in rows),E=max(r['ke'] for r in rows))
    # Both the check function and review_coarse_tails see this module global;
    # pooled and background calls therefore use the same replacement.
    module.JointReview=L2JointReview
    return module


def normalization_factor(piece):
    y=int(piece['Y']); w={k:F(v) for k,v in piece['local']['weights'].items()}
    grid=10**60
    # Independent integer construction of floor(grid/sqrt(y)).
    n=isqrt(y*grid*grid)//y
    radial=F(n,grid)
    assert y*radial*radial<=1<y*F(n+1,grid)**2
    coefficients=[F(1),3*w['D']+2*w['S']+w['vL'],
        6*w['R']+3*w['vD']+2*w['vS'],2*w['C']+6*w['vR'],2*w['vC']]
    z=sum((c*radial**j for j,c in enumerate(coefficients)),F(0))
    reciprocal=1/z
    c=F((reciprocal.numerator*10**30+reciprocal.denominator-1)//reciprocal.denominator,10**30)
    assert 0<1/z<=c<1
    return dict(X=int(piece['X']),Y=y,radial_lower=radial,
                normalizer_lower=z,factor=c)


def upper_normalization_factor(row):
    """Full two-field reference polynomial, including physical multiplicities."""
    y=int(row['Y']); grid=10**60
    n=isqrt(y*grid*grid)//y; radial=F(n,grid)
    assert y*radial*radial<=1<y*F(n+1,grid)**2
    degree=dict(L=0,D=1,S=1,R=2,C=3)
    multiplicity=dict(L=1,D=3,S=2,R=6,C=2)
    z=F(0)
    assert set(row['weights'])==set(row['reserved_weights'])
    for kind,value in row['weights'].items():
        assert len(kind)==2
        d=sum(degree[t] for t in kind)
        m=prod(multiplicity[t] for t in kind)
        z+=m*(F(value)*radial**d+F(row['reserved_weights'][kind])*radial**(d+1))
    assert z>=1 and F(row['weights']['LL'])==1
    reciprocal=1/z
    c=F((reciprocal.numerator*10**30+reciprocal.denominator-1)//reciprocal.denominator,10**30)
    assert 0<reciprocal<=c<=1
    return dict(X=int(row['X']),Y=y,radial_lower=radial,normalizer_lower=z,factor=c)


def normalize_price_row(row,source):
    piece=next(p for p in source['middle']['pieces'] if int(p['X'])==row['X'])
    record=normalization_factor(piece); c=record['factor']
    prices=row['prices']
    old_e=F(prices['SE'])+F(prices['GE'])
    row['unscaled_chosen_E_cap']=str(old_e)
    for key in prices:
        if key!='matching_increment':
            prices[key]=str(c*F(prices[key]))
    assert F(prices['SE'])+F(prices['GE'])==c*old_e
    record['chosen_E_reserve']=(1-c)*old_e
    record['chosen_E_cap_retained']=old_e
    normalization_rows.append(record)


NORMALIZED_SUBSTITUTIONS=[
    ("assert 2*qi*r['i2']<=rr['SE']+rr['GE']",
     "assert 2*qi*r['i2']<=F(raw_row['unscaled_chosen_E_cap'])"),
    ('Tk=t*new_matching',
     "Tk=t*new_matching\n    chosen_E_cap=t*sum((F(row['unscaled_chosen_E_cap'])for row in raw['rows']),F(0))"),
    ("T=Tk+chosen['SE']+chosen['GE']+chosen['other_s']+chosen['other_a']+su+au+F('1e-12')",
     "T=Tk+chosen_E_cap+chosen['other_s']+chosen['other_a']+su+au+F('1e-12')"),
    ("mean_error=R*exp(Tk+chosen['SE']+chosen['GE'])",
     'mean_error=R*exp(Tk+chosen_E_cap)')]


def normalize_first_source(source):
    out=deepcopy(source)
    factors=[normalization_factor(p)['factor'] for p in source['middle']['pieces']]
    for key in ('U0','positive','sharp','variation'):
        original=F(source['middle'][key]['hi'])
        assigned=[F(p['charges'][key].get('exact_hi',p['charges'][key]['hi'])) for p in source['middle']['pieces']]
        slack=original-sum(assigned,F(0)); assert slack>=0
        new=slack+sum((c*v for c,v in zip(factors,assigned)),F(0))
        assert 0<new<=original
        out['middle'][key]=dict(source['middle'][key],lo='0',exact_lo='0',hi=str(new),exact_hi=str(new))
        first_normalization[key]=dict(old=str(original),new=str(new),retained_rounding_slack=str(slack))
    return out


def normalized_invariant_price(source):
    total=F(0)
    for piece in source['middle']['pieces']:
        c=normalization_factor(piece)['factor']; x=int(piece['X']);loc=piece['local']
        vd,ws=F(loc['weights']['vD']),F(loc['weights']['S'])
        i2,i3=(F(z.get('exact_hi',z['hi'])) for z in piece['degree_charges'][:2])
        total+=c*(2*vd*i2+F(12*x,x-3)*ws*i3)
    assert 0<total<=F(source['middle']['U0']['hi'])
    first_normalization['invariant_background_new']=str(total)
    return total


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--a',required=True)
    parser.add_argument('--design',type=Path,default=ROOT/'research/push_2026_10_25/design.json')
    parser.add_argument('--source',type=Path)
    parser.add_argument('--evidence',type=Path)
    parser.add_argument('--K',type=int,default=890666)
    parser.add_argument('--author',type=Path,required=True)
    parser.add_argument('--first-normalization',action='store_true')
    parser.add_argument('--upper-normalization',action='store_true')
    parser.add_argument('--density',default='1')
    parser.add_argument('--output',type=Path,default=HERE/'independent_normalized_repair_scalar.json')
    args=parser.parse_args()
    density=F(args.density); assert 1<=density<=F(1014587,10**6)
    global UPPER_NORMALIZATION,DENSITY_RESTORATION
    UPPER_NORMALIZATION=args.upper_normalization
    DENSITY_RESTORATION=density>1
    text=textwrap.dedent(inspect.getsource(BASE.main))
    edits=[
        ("design_path = ROOT/'research/push_2026_10_25/design.json'",
         'design_path = SELECTED_DESIGN_PATH'),
        ("paths = {k:(design_path.parent/v).resolve() for k,v in design['inputs'].items()}",
         "paths = {k:(design_path.parent/v).resolve() for k,v in design['inputs'].items()}\n    paths.update(SELECTED_PATH_OVERRIDES)"),
        ("old['prices']['other_a'] = str(price['new_a'])",
         "old['prices']['other_a'] = str(price['new_a'])\n            normalize_price_row(old,source)"),
        ('adapted = original',
         'substitutions.extend(NORMALIZED_SUBSTITUTIONS)\n    adapted = original'),
        ('independent_raw=independent_raw, independent_invariant_price=invariant_price)',
         'independent_raw=independent_raw, independent_invariant_price=invariant_price, normalization_factor=normalization_factor)')]
    scalar_substitutions=list(NORMALIZED_SUBSTITUTIONS)
    if args.first_normalization:
        source_read="source, evidence, upper, bundle = (read(paths[k]) for k in ('source','evidence','upper','envelopes'))"
        edits.append((source_read,source_read+'\n    source=normalize_first_source(source)'))
        scalar_substitutions.append(("symmetric_delta+=up((F(w['vD'])+F(w['vS']))*coefficient*",
            "symmetric_delta+=normalization_factor(piece)['factor']*up((F(w['vD'])+F(w['vS']))*coefficient*"))
    if density>1:
        edits.append(("x = moment*(-F(35,36)*I(args.K).log()).exp()/2",
                      "x = moment*(-(1-DENSITY/36)*I(args.K).log()).exp()/2"))
    adapted=text
    for old,new in edits:
        assert adapted.count(old)==1
        adapted=adapted.replace(old,new)
    namespace=dict(BASE.main.__globals__,primitive_prices=MERGE.rebuilt_prices,
        normalize_price_row=normalize_price_row,NORMALIZED_SUBSTITUTIONS=scalar_substitutions,
        normalization_factor=normalization_factor,normalize_first_source=normalize_first_source,
        SELECTED_DESIGN_PATH=args.design.resolve(),
        SELECTED_PATH_OVERRIDES={k:v.resolve() for k,v in [('source',args.source),('evidence',args.evidence)] if v is not None})
    if args.first_normalization:
        namespace['invariant_price']=normalized_invariant_price
    if density>1 or args.upper_normalization:
        namespace['load_module']=density_module_loader
        namespace['DENSITY']=density
    exec(compile(adapted,str(Path(__file__).resolve()),'exec'),namespace)
    sys.argv=[str(BASE.__file__),'--a',args.a,'--K',str(args.K),
              '--author',str(args.author),'--output',str(args.output)]
    namespace['main']()
    result=json.loads(args.output.read_text());author=json.loads(args.author.read_text())
    assert author.get('norm_normalization') is not None
    assert len(normalization_rows)==33
    norm={r['X']:r for r in author['norm_normalization']['pieces']}
    for row in normalization_rows:
        for key in ('Y','radial_lower','normalizer_lower','factor'):
            assert F(row[key])==F(norm[row['X']][key]),(row['X'],key)
    reserve=sum((r['chosen_E_reserve'] for r in normalization_rows),F(0))
    assert reserve==F(author['norm_normalization']['chosen_E_price_reserve'])
    if args.first_normalization:
        assert author.get('first_normalization') is not None
        for key in ('U0','positive','sharp','variation'):
            assert first_normalization[key]==author['first_normalization'][key]
        assert F(first_normalization['invariant_background_new'])==F(author['first_normalization']['invariant_background']['new'])
        independent_sym=F(result['invariant_error_coupon']['symmetric_per_tag_at_source'])
        assert independent_sym==F(author['first_normalization']['symmetric_per_tag']['new'])
        first_normalization['symmetric_per_tag_new']=str(independent_sym)
    else:
        assert author.get('first_normalization') is None
    merge={row['X']:row for row in author['new_merge_prices']['pieces']}
    for row in result['independent_C2_prices']:
        for key,field in [('old_G_s_and_a','old_symmetric_and_skew'),
                ('new_G_s','new_symmetric'),('new_G_a','new_skew'),('gS','gS'),('gA','gA')]:
            assert F(row[key])==F(merge[row['X']][field]),(row['X'],key)
    result['status']=('PASS_INDEPENDENT_FULLY_NORMALIZED_C2_G_COMPLETE_SCALAR' if args.first_normalization
                      else 'PASS_INDEPENDENT_NORMALIZED_C2_G_COMPLETE_SCALAR')
    if density>1:
        assert F(author['density_exponent'])==density
        result['status']='PASS_INDEPENDENT_DENSITY_NORMALIZED_C2_G_COMPLETE_SCALAR'
        result['density_exponent']=str(density)
        result['epsilon']=str(F(args.a)/(72-density))
        result['density_restoration_audit']=dict(density_joint_audit,
            formula='max(0,ell/M,(ell-sqrt(chi*((1+chi)*C^2-ell^2)))/(1+chi)); chi=0 returnsell',
            all_individual_and_pooled_calls=True,
            old_bounded_range_branches=False)
    if args.upper_normalization:
        assert len(upper_normalization_rows)==310
        assert author.get('upper_normalization') is not None
        upper_author=author['upper_normalization']
        author_rows=upper_author.get('pieces',upper_author.get('rows'))
        assert author_rows is not None
        by_x={int(row['X']):row for row in author_rows}
        for row in upper_normalization_rows:
            assert F(row['factor'])==F(by_x[row['X']]['factor'])
        result['upper_normalization_independent_rows']=[{k:str(v) if isinstance(v,F) else v for k,v in row.items()} for row in upper_normalization_rows]
        result['upper_normalization_scope']='Every upper-band comparison polynomial scaled before independent charge transport and summation; physical multiplicities retained; tail unchanged.'
    if density>F(507,500):
        gate=HERE/'independent_middle_histogram_review.json'
        audit=json.loads(gate.read_text())
        assert audit['status']=='PASS_INDEPENDENT_JOINT_HISTOGRAM_DENSITY_1014587_1000000'
        assert F(audit['theta'])>=density
        result['source_sha256'][str(gate.relative_to(ROOT))]=sha256(gate.read_bytes()).hexdigest()
        result['density_histogram_gate']=str(gate.relative_to(ROOT))
    result['selected_design']=str(args.design.resolve().relative_to(ROOT))
    result['selected_source_overrides']={k:str(v.resolve().relative_to(ROOT)) for k,v in [('source',args.source),('evidence',args.evidence)] if v is not None}
    result['normalization_independent_rows']=[{k:str(v) if isinstance(v,F) else v for k,v in row.items()} for row in normalization_rows]
    result['normalization_chosen_E_reserve']=str(reserve)
    result['normalization_adapter']={'base_main_sha256':sha256(text.encode()).hexdigest(),
        'adapted_main_sha256':sha256(adapted.encode()).hexdigest(),
        'main_substitutions':edits,'scalar_substitutions':scalar_substitutions}
    if args.first_normalization:
        result['first_normalization_independent']=first_normalization
    for path in [Path(__file__),ROOT/'research/four_routes_2026_10_26/coordinator_review/NORMALIZED_COMPARISON_PRICES.md']:
        result['source_sha256'][str(path.relative_to(ROOT))]=sha256(path.read_bytes()).hexdigest()
    result['scope']='Independent full scalar,33 direct C2/G prices,33 rational normalization factors. Actual unnormalized chosen-E cap retained directly in T and mean-error exponent. Density and first-stage extensions apply only when explicitly recorded; their physical/induction proofs are separately reviewed premises.'
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(result['status'],result['theta']['hi'],'closes',result['closes'],flush=True)


if __name__=='__main__':main()
