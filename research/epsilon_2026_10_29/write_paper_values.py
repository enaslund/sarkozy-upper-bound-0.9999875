#!/usr/bin/env python3
"""Generate, or independently compare, the selected paper values and ledger.

Every displayed inequality is rounded strictly outward with integer
arithmetic. This script never selects a candidate or tests an analytic proof.
"""
from fractions import Fraction as F
from pathlib import Path
from decimal import Decimal,localcontext
import argparse,json
HERE=Path(__file__).resolve().parent;PAPER=HERE.parents[1]/'paper'


def decimal(x,places=12,upper=True):
    scale=10**places;v=x*scale
    n=v.numerator//v.denominator+1 if upper else (v.numerator-1)//v.denominator
    return f'{n//scale}.{n%scale:0{places}d}'


def fraction(x):return rf'\frac{{{x.numerator}}}{{{x.denominator}}}'


def contents(path):
    r=json.loads(path.read_text())['results'][0];base=r['complete_base']
    a,theta,epsilon=map(F,(r['a'],r['density'],r['epsilon']))
    assert epsilon==a/(72-theta)and F(r['theta']['hi'])<1
    with localcontext()as ctx:
        ctx.prec=35;dec=Decimal(epsilon.numerator)*10**5/Decimal(epsilon.denominator)
        eps_text=str(dec)[:16]
    vals=''
    for key,value in [('A',fraction(a)),('Density',fraction(theta)),('Exponent',fraction(epsilon)),
        ('Decimal',eps_text+r'\ldots\cdot10^{-5}'),('K',r['K']),
        ('Theta',decimal(F(r['theta']['hi']),9)),('Anchor',r'\frac{8896611739}{10000000000000}')]:
        vals+=rf'\newcommand{{\FourRoutes{key}}}{{{value}}}'+'\n'
    ledger=base['ledger'];comp=base['components'];mean=r['mean_allocation']
    # Keep the common Table 13 bounds used by the independent middle calculation
    # and the Lean primitive ledger. A fresh interval must lie strictly inside.
    shared_bounds={'S':'0.008981913739', 'A':'0.985245889185', 'T':'0.610594125990',
                   r'\mathcal E':'0.785417906625','J':'0.264252164235',
                   r'\Delta_u':'0.000716967431'}
    def bound(name,v,sign):
        upper=sign=='<'
        edge=F(v['hi' if upper else 'lo'])
        if name in shared_bounds:
            target=shared_bounds[name]
            assert (edge < F(target) if upper else F(target) < edge), (name, edge, target)
            return target
        return decimal(edge,upper=upper)
    native=r['native_survivor'];error=comp['mean_error']
    m1={'lo':str(1+F(native['lo'])-F(error['hi']))}
    entries=[('B','<',ledger['B']),('L_0','<',ledger['L']),
        ('S','<',ledger['S']),('A','<',ledger['A']),('T','<',ledger['T']),('D','>',ledger['D']),
        (r'\mathcal E','<',comp['E']),('m_1','>',m1),('R_I','<',ledger['RI']),('J','<',comp['J']),
        ('W','<',comp['W']),(r'D_{\rm var}','>',comp['variance']),
        (r'\Delta_\alpha','>',mean['alpha']),(r'\Delta_M','>',mean['matching']),
        (r'\Delta_O','>',mean['odd_K']),(r'\Delta_K','>',mean['even_K']),
        (r'\Delta_u','>',mean['gross_upper']),(r'\mathcal R_u','<',mean['upper_error'])]
    table=r'''\begin{table}[ht]
\centering
\caption{The improved closing ledger. Bounds are rounded outward from the
complete enclosures; the closing uses the enclosures themselves.}
\label{tab:four-routes-ledger}
\begin{tabular}{@{}lr@{\qquad}lr@{}}
\toprule
quantity & bound & quantity & bound\\
\midrule
'''
    for i in range(0,len(entries),2):
        cells=['$'+name+'$ & $'+sign+bound(name,v,sign)+'$'for name,sign,v in entries[i:i+2]]
        table+=' & '.join(cells)+r'\\'+'\n'
    table+=r'''\bottomrule
\end{tabular}
\end{table}
'''
    return {'four_routes_values.tex':vals,'four_routes_ledger.tex':table}


def main():
    p=argparse.ArgumentParser();p.add_argument('--author',type=Path,required=True)
    p.add_argument('--check',action='store_true');args=p.parse_args()
    for name,value in contents(args.author).items():
        if args.check:assert (PAPER/name).read_text()==value,name
        else:(PAPER/name).write_text(value)
    print('PASS_PAPER_VALUES_AND_OUTWARD_LEDGER'if args.check else 'WROTE_PAPER_VALUES_AND_OUTWARD_LEDGER')


if __name__=='__main__':main()
