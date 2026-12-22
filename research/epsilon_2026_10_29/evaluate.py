#!/usr/bin/env python3
"""Complete author assembly; promotion requires the independent verifier."""
from fractions import Fraction as F
from pathlib import Path
import argparse,json,sys,time
sys.dont_write_bytecode=True
from inspect_baseline import load,encode
import full_mean
import upper_prices


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--root-rows', type=Path, required=True)
    p.add_argument('--a',nargs='+',required=True)
    p.add_argument('--K',type=int,default=910000)
    p.add_argument('--author-output',type=Path)
    p.add_argument('--density',default='1')
    p.add_argument('--output',type=Path,required=True)
    args=p.parse_args();start=time.monotonic()
    author,case,source,norm=load();I=author.R.I
    print('Loaded complete physical construction',flush=True)
    resource=full_mean.resources(case,source)
    gates=full_mean.residuals(case)
    import upper_normalization
    finite,changes=upper_prices.install(case,I,upper_normalization.factors(case.upper), args.root_rows)
    theta=F(args.density)
    assert theta>=1
    if theta>1:
        from density_restoration_diagnostic import new_restore
        import restoration,piece_cap_restoration
        restoration.restore=new_restore;piece_cap_restoration.restore=new_restore
    results=[]
    for aa in args.a:
        a=F(aa);assert a<=F('.00091');iv=lambda z:I(z['lo'],z['hi'])
        value=case.evaluate(a,args.K,restoration_anchor=a)
        grow=(2*(a-case.a0)*I(case.budget)).exp()
        reserve=F(norm['chosen_E_price_reserve'])*grow
        old_error=iv(value['components']['mean_error'])
        error=old_error*reserve.exp()
        value['ledger']['T']=(iv(value['ledger']['T'])+reserve).record()
        value['ledger']['M']=(iv(value['ledger']['M'])-(error-old_error)).record()
        value['components']['mean_error']=error.record()
        value['theta']=(iv(value['theta'])+(error-old_error)/64).record()
        value=author.R.replace_index(value)
        B,S,A,RI=(iv(value['ledger'][k]) for k in ('B','S','A','RI'))
        W=B*(S+A).exp()*((1+RI/2*(-(1-theta/36)*I(args.K).ln()).exp())**6-1)
        oldtheta=iv(value['theta'])-iv(value['components']['W'])+W
        value['components']['W']=W.record()
        value['theta']=oldtheta.record()
        restored=case.restoration(a)
        # Keep exactly the degree-one native mean. All other native coupons
        # are returned, so there is no overlap with the four new families.
        native=restored['positive_mean_terms'][1]+restored['extra_by_degree'][1]
        former=iv(value['components']['positive_mean'])+iv(value['components']['extra_mean'])
        fs,save=finite(a)
        parts=full_mean.allocation(I,grow*case.totals['BF'],iv(value['ledger']['U']),
                                  grow*case.invariant_background_price,case.Q,
                                  fs[0],fs[1],error)
        final=oldtheta+(former-native)/64-parts['gross_middle']-parts['gross_upper']+parts['upper_error']
        # A simple universal cap for all selected-only pair/quartic gains.
        minimum=min(c.lo for c in restored['system'].caps)
        assert minimum>=2 and (I(1)/(minimum**2)).hi<=F(1,4)
        record=dict(a=str(a),K=args.K,density=str(theta),epsilon=str(a/(72-theta)),
                    theta=final.record(),old_theta_with_new_upper=oldtheta.record(),
                    native_survivor=native.record(),returned_native=(former-native).record(),
                    mean_allocation={k:v.record() for k,v in parts.items()},
                    finite_upper=[v.record() for v in fs],upper_savings=[v.record() for v in save],
                    complete_base=value)
        results.append(record)
        if args.author_output:
            author_data=dict(case.astra_preparation,density_exponent=str(theta),full=value)
            args.author_output.write_text(json.dumps(encode(author_data),indent=2)+'\n')
        args.output.write_text(json.dumps(dict(status='COMPLETE_AUTHOR_ARITHMETIC_ASSEMBLY',
            resources=resource,residuals=gates,results=results,seconds=time.monotonic()-start),indent=2)+'\n')
        print('POINT',float(a),'theta',float(final.hi),'epsilon',float(a/(72-theta)),flush=True)


if __name__=='__main__':main()
