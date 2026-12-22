#!/usr/bin/env python3
"""Independent complete scalar replay of the accepting C2 repair.

Uses the historical independent scalar assembler, never the author Candidate,
reclose, or constant_repair_scalar implementation. Rebuilds all 33 changed
prices directly from primitive polynomial coefficients with rounding slack.
Shared premises: authenticated native local bounds, degree charges, envelope
proofs, and the existing independently proved scalar restoration formulas.
"""
from fractions import Fraction as F
from hashlib import sha256
from math import comb
from pathlib import Path
import argparse
import importlib.util
import inspect
import json
import sys
import textwrap
import time

sys.dont_write_bytecode = True
assert __debug__, 'Assertions must be enabled.'
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
BASE = ROOT/'research/advance_2026_10_24'
GRID = 10**30


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


def up(x):
    x = F(x)
    return F((x.numerator*GRID+x.denominator-1)//x.denominator, GRID)


def primitive_prices(piece):
    """Construct the modified polynomial, then retain old rounding slack."""
    x = int(piece['X']); local = piece['local']; w = local['weights']
    assert x >= 2**24
    c, vc = F(w['C']), F(w['vC'])
    i3, i4 = (F(v['hi']) for v in piece['degree_charges'][1:])
    s3, s4, a3 = (F(local[k]['hi']) for k in ('S3', 'S4', 'A3'))
    assert s3 >= 2*c and s4 >= 2*vc
    old_s = up(up(s3)*up(i3)+up(s4)*up(i4))
    old_a = up(up(a3)*up(i3))
    slack_s = old_s-s3*i3-s4*i4
    slack_a = old_a-a3*i3
    assert slack_s >= 0 and slack_a >= 0
    # I5 <= I3/X; gamma_b^2 <= r^2/(1-1/X)^2.
    new_c_s = 2*c*i3*x/(x-1)**2
    new_c_a = 2*c*i4*x/(x-1)
    new_s = (s3-2*c)*i3+s4*i4+new_c_s+slack_s
    new_a = a3*i3+new_c_a+slack_a
    assert 0 <= new_s < old_s and new_a > old_a
    assert new_c_s+new_c_a < 2*c*i3
    return dict(X=x, old_s=old_s, old_a=old_a, new_s=new_s, new_a=new_a,
                symmetric_rounding_slack=slack_s, skew_rounding_slack=slack_a,
                old_C_s=2*c*i3, new_C_s=new_c_s, new_C_a=new_c_a,
                folded_C_s_retained=2*vc*i4)


def invariant_price(source):
    """Rebuild invariant background by excluding every noninvariant tag."""
    beta = F(source['advance_reference_bracket']['beta'])
    invariant = total = F(0)
    for piece in source['middle']['pieces']:
        loc = piece['local']; x = int(piece['X'])
        vd, s = F(loc['weights']['vD']), F(loc['weights']['S'])
        i2, i3, _ = (F(z.get('exact_hi', z['hi'])) for z in piece['degree_charges'])
        pol = F(loc['polarization_coefficient']['hi'])
        assigned = 2*beta*vd*i2+(2*vd*pol+12*s*x/(x-3))*i3
        noninvariant = 2*(beta-1)*vd*i2+2*vd*pol*i3
        target = F(piece['charges']['U0'].get('exact_hi', piece['charges']['U0']['hi']))
        assert 0 <= noninvariant <= assigned <= target
        invariant += 2*vd*i2+12*s*x/(x-3)*i3
        total += target
    assert 0 <= invariant <= total <= F(source['middle']['U0']['hi'])
    return invariant


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--a', default='4443/5000000')
    parser.add_argument('--K', type=int, default=890666)
    parser.add_argument('--author', type=Path)
    parser.add_argument('--output', type=Path, default=HERE/'independent_constant_repair_scalar.json')
    args = parser.parse_args(); started = time.monotonic()
    read = lambda p: json.loads(p.read_text())
    design_path = ROOT/'research/push_2026_10_25/design.json'
    design = read(design_path)
    paths = {k:(design_path.parent/v).resolve() for k,v in design['inputs'].items()}
    for k,p in paths.items():
        assert sha256(p.read_bytes()).hexdigest() == design['input_sha256'][k], k
    source, evidence, upper, bundle = (read(paths[k]) for k in ('source','evidence','upper','envelopes'))
    plan = source['further_root_construction']
    for name,digest in plan['source_sha256'].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == digest, name
    assert len(source['middle']['pieces']) == 33
    prices = [primitive_prices(p) for p in source['middle']['pieces']]
    a = F(args.a); assert F(design['a']) <= a <= F(9,10000)
    reviewer = load_module('constant_repair_frozen_independent', BASE/'envelopes/check_beta_scalar.py')
    original_inputs = reviewer.piece_inputs
    def independent_inputs(source, evidence, variant):
        result = original_inputs(source, evidence, variant)
        changes = {int(v['X']):v for v in plan['changes']}
        for piece,row in zip(source['middle']['pieces'],result['rows']):
            assert int(piece['X']) == int(row['X'])
            law = piece['local'].get('further_root_law')
            if not law:
                assert int(row['X']) not in changes
                continue
            chosen = changes[int(row['X'])]
            assert all(law[k] == chosen[k] for k in ('family','parameter','single_ratio','single_variance'))
            assert piece['local']['weights'] == chosen['new_weights']
            assert law['fixed_induced_halves'] and int(law['minimum_prime']) == int(row['X'])
            count = int(row['count'])
            row['M'] = str(up(F(law['single_ratio'])**count))
            row['chi'] = str(up((1+F(law['single_variance']))**count-1))
        return result
    def independent_raw(provider, source, parameter):
        raw = provider(source, parameter)
        assert len(raw['rows']) == len(prices)
        for old,price in zip(raw['rows'],prices):
            assert old['X'] == price['X']
            assert F(old['prices']['other_s']) == price['old_s']
            assert F(old['prices']['other_a']) == price['old_a']
            old['prices']['other_s'] = str(price['new_s'])
            old['prices']['other_a'] = str(price['new_a'])
        totals = {k:sum((F(row['prices'][k]) for row in raw['rows']),F(0))
                  for k in raw['rows'][0]['prices']}
        totals['S_middle'] = totals['SF']+totals['SE']+totals['other_s']
        totals['A_middle'] = totals['GF']+totals['GE']+totals['other_a']
        raw['totals'] = {k:str(v) for k,v in totals.items()}
        print('PASS_INDEPENDENT_33_PIECE_PRICES', flush=True)
        return raw
    original = textwrap.dedent(inspect.getsource(reviewer.check))
    substitutions = [
        ("bg=exp((middle['U0']-S/4)/beta)", 'bg=exp(t*independent_invariant_price(source))'),
        ('raw=raw_provider(source,law_parameter)', 'raw=independent_raw(raw_provider,source,law_parameter)')]
    adapted = original
    for before,after in substitutions:
        assert adapted.count(before) == 1
        adapted = adapted.replace(before,after)
    namespace = dict(reviewer.check.__globals__, piece_inputs=independent_inputs,
                     independent_raw=independent_raw, independent_invariant_price=invariant_price)
    exec(compile(adapted, str(Path(__file__).resolve()), 'exec'), namespace)
    print('START_INDEPENDENT_COMPLETE_SCALAR', a, args.K, flush=True)
    result = namespace['check'](source,evidence,upper,a,args.K,
        law_parameter=F(design['law_parameter']),bundle=bundle,root_variant='modular',
        background=(1,2),mean_degree=4,higher=True,anchor=a,tail_pool=2**31,
        invariant_error=True,invariant_orbits=True,piece_product_caps=True)
    checkpoint = args.output.with_name(args.output.stem+'_before_padic.json')
    checkpoint.write_text(json.dumps(result,indent=2)+'\n')
    print('COMPLETE_SCALAR_DONE_START_INDEPENDENT_PADIC', time.monotonic()-started, flush=True)
    padic = load_module('constant_repair_independent_padic',
        ROOT/'research/improvements_2026_10_25/global/check_padic_moment.py')
    cap,enclosure = padic.cap(a,int(source['middle']['Q']),args.K)
    I = padic.I
    iv = lambda v: I(F(v['lo']),F(v['hi']))
    B,S,A,T,L = (iv(result['ledger'][k]) for k in ('B','S','A','T','L'))
    E,PF,PQ,error = (iv(result['components'][k]) for k in ('E','positive_mean','extra_mean','mean_error'))
    moment = I(cap)
    def power(z,n):
        answer = I(1)
        for _ in range(n):
            answer = answer*z
        return answer
    J = B*T.exp()*power(moment,6)/64
    x = moment*(-F(35,36)*I(args.K).log()).exp()/2
    W = B*(S+A).exp()*sum((comb(6,j)*power(x,j) for j in range(1,7)),I(0))
    theta = (63*(L+E)+error-PF-PQ)/64+J+W
    record = lambda z: dict(lo=str(z.lo),hi=str(z.hi))
    result['ledger']['RI'] = record(moment)
    result['components'].update(J=record(J),W=record(W))
    result['theta'] = record(theta); result['closes'] = theta.hi < 1
    result['status'] = 'PASS_INDEPENDENT_ACCEPTING_C2_COMPLETE_SCALAR'
    result['finite_padic_index'] = dict(operative_upper=str(cap),independent_interval=record(enclosure))
    result['independent_C2_prices'] = [dict((k,str(v) if isinstance(v,F) else v) for k,v in p.items()) for p in prices]
    result['independent_C2_totals'] = {k:str(sum((p[k] for p in prices),F(0)))
        for k in ('old_C_s','new_C_s','new_C_a','folded_C_s_retained')}
    result['adapter'] = dict(original_function_sha256=sha256(original.encode()).hexdigest(),
        adapted_function_sha256=sha256(adapted.encode()).hexdigest(),substitutions=substitutions,
        inherited_independent_assembly=str((BASE/'envelopes/check_beta_scalar.py').relative_to(ROOT)))
    if args.author:
        author = read(args.author)
        value = author.get('full',author)
        result['author_comparison'] = reviewer.compare(result,value)
        by_x = {row['X']:row for row in author['new_prices']['pieces']}
        for price in prices:
            other = by_x[price['X']]
            assert price['old_C_s'] == F(other['old_symmetric_deletion'])
            assert price['new_C_s'] == F(other['new_symmetric'])
            assert price['new_C_a'] == F(other['new_skew'])
        assert len(by_x) == len(prices)
    files = [Path(__file__),design_path,*paths.values()]
    for module in list(sys.modules.values()):
        name = getattr(module,'__file__',None)
        if name:
            p = Path(name).resolve()
            if p.is_relative_to(ROOT) and p.is_file(): files.append(p)
    if args.author: files.append(args.author.resolve())
    result['source_sha256'] = {str(p.relative_to(ROOT)):sha256(p.read_bytes()).hexdigest() for p in sorted(set(files))}
    result['seconds'] = time.monotonic()-started
    result['scope'] = 'Independent full scalar and 33-piece C2 price replay. Physical accepting-law proof and existing native/envelope lemmas are explicit shared premises. No selected source or paper edited.'
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(result['status'],'Theta',result['theta']['hi'],'closes',result['closes'],flush=True)


if __name__ == '__main__':
    main()
