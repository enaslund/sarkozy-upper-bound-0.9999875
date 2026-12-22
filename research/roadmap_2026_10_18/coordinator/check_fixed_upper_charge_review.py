#!/usr/bin/env python3
"""Independent conservative replay of fixed-cardinality upper-band charges.

Uses rectangle bounds on 1/log(t), not the author's secant/tangent formula.
The implementation imports only coordinator arithmetic, not item06 code.
"""
from fractions import Fraction as F
from pathlib import Path
from functools import lru_cache
import json,hashlib,argparse
import check_upper_block_charge_review as R

@lru_cache(None)
def E(x):
    # Quantize every positive Taylor term outward to keep denominators small.
    if x<0:
        lo,hi=E(-x)
        return R.down(1/hi),R.up(1/lo)
    shifts=0
    while x>1:x/=2;shifts+=1
    tlo=thi=lo=hi=F(1)
    for j in range(1,65):
        tlo=R.down(tlo*x/j);thi=R.up(thi*x/j)
        lo=R.down(lo+tlo);hi=R.up(hi+thi)
    hi=R.up(hi+thi*x/65/(1-x/66))
    for _ in range(shifts):lo,hi=R.down(lo*lo),R.up(hi*hi)
    return lo,hi


def cells_for(X,Y,a,subdiv):
    b0,b1=X.bit_length()-1,Y.bit_length()-1
    assert X==2**b0 and Y==2**b1 and X<Y
    out=[]
    for j in range((b1-b0)*subdiv):
        lo=F(b0)+F(j,subdiv);hi=lo+F(1,subdiv)
        v0=(lo*R.LN2LO,lo*R.LN2HI);v1=(hi*R.LN2LO,hi*R.LN2HI)
        q=1/(2*a*v1[1]);n=q.numerator//q.denominator
        assert n>=1 and 2*a*n*v1[1]<=1
        P=(E(2*a*n*v1[0])[0],E(2*a*n*v1[1])[1])
        out.append((v0,v1,n,P))
    return out


def bound_degree(cells,a,s):
    k=s-1;eps=F(2411,5000000)/cells[0][0][0]
    main=restart=jumps=F(0);prev=None;endpoint=None
    for v0,v1,n,P in cells:
        g=(P[0]/n,P[1]/n)
        left=E(-k*v0[0])[1]
        right=E(-k*v1[1])[0]
        if k:
            integ=(left-right)/(k*v0[0])
        else:
            integ=(v1[1]-v0[0])/v0[0]
        assert integ>=0
        main+=g[1]*integ
        restart+=P[1]*E(-s*v0[0])[1]
        if prev is None:endpoint=g[1]*left/v0[0]
        else:jumps+=max(F(0),g[1]-prev[0])*left/v0[0]
        prev=g
    return R.up(restart+(F(1,2)+eps)*main+2*eps*(endpoint+jumps))


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--source',type=Path,required=True);ap.add_argument('--bits',type=int,default=100);ap.add_argument('--subdivisions',type=int,default=16);ap.add_argument('--output',type=Path,required=True);args=ap.parse_args()
    data=json.loads(args.source.read_text());a=F(data['a']);S=A=F(0);rows=[]
    for row in data['upper']['pieces']:
        X,Y=int(row['X']),min(int(row['Y']),2**args.bits)
        if X>=Y:continue
        assert X>=4800162889 and 1/(2*a)<=F(50000,27)
        cells=cells_for(X,Y,a,args.subdivisions);charges={}
        ds={int(d) for kind in ('repair','deletion') for d,c in row['comparison'][kind].items() if F(c)}
        bydegree={d:bound_degree(cells,a,F(d,2)) for d in ds}
        for kind in ('repair','deletion'):
            charges[kind]=R.up(sum((F(c)*bydegree[int(d)] for d,c in row['comparison'][kind].items() if F(c)),F(0)))
        S+=charges['repair']+charges['deletion'];A+=charges['repair']
        rows.append(dict(X=X,Y=Y,cells=len(cells),min_count=min(z[2] for z in cells),max_count=max(z[2] for z in cells),repair_upper=R.show(charges['repair']),deletion_upper=R.show(charges['deletion'])))
        print('band',X.bit_length()-1,Y.bit_length()-1,flush=True)
        E.cache_clear()
    ta=R.singleton_polynomial(data['upper']['tail_comparison']['repair'],args.bits,a)
    te=R.singleton_polynomial(data['upper']['tail_comparison']['deletion'],args.bits,a)
    S=R.up(S+ta+te);A=R.up(A+ta)
    out=dict(status='INDEPENDENT_FIXED_CARDINALITY_UPPER_PASS',source_sha256=hashlib.sha256(args.source.read_bytes()).hexdigest(),script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),arithmetic_module_sha256=hashlib.sha256(Path(R.__file__).read_bytes()).hexdigest(),boundary_bits=args.bits,subdivisions=args.subdivisions,a=str(a),S_upper=R.show(S),A_upper=R.show(A),S_exact=str(S),A_exact=str(A),rows=rows,scope='Conservative independent rectangle integration; inherited uniform local caps and final global integration remain separate')
    args.output.write_text(json.dumps(out,indent=2)+'\n');print(out['status'],out['S_upper'],out['A_upper'])

if __name__=='__main__':main()
