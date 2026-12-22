#!/usr/bin/env python3
"""Independent exact-histogram plus analytic-cell charge authentication.

Uses coordinator arithmetic only, with a separately implemented interval
secant integral. Inputs are finite candidate choices, not executable
item03/item06 functions.
"""
from pathlib import Path
from fractions import Fraction as F
from functools import lru_cache
from collections import defaultdict
import argparse,csv,hashlib,json
from check_fixed_middle_complete_review import log_bounds
import check_upper_block_charge_review as R
from check_fixed_upper_charge_review import E

class I:
    def __init__(self,lo,hi=None):self.lo=F(lo);self.hi=F(lo if hi is None else hi)
    @staticmethod
    def v(x):return x if isinstance(x,I) else I(x)
    def __add__(self,b):
        b=I.v(b);return I(R.down(self.lo+b.lo),R.up(self.hi+b.hi))
    __radd__=__add__
    def __neg__(self):return I(-self.hi,-self.lo)
    def __sub__(self,b):return self+-I.v(b)
    def __rsub__(self,b):return I.v(b)+-self
    def __mul__(self,b):
        b=I.v(b);z=[x*y for x in (self.lo,self.hi) for y in (b.lo,b.hi)];return I(R.down(min(z)),R.up(max(z)))
    __rmul__=__mul__
    def reciprocal(self):
        assert self.lo>0 or self.hi<0
        return I(R.down(1/self.hi),R.up(1/self.lo))
    def __truediv__(self,b):return self*I.v(b).reciprocal()
    def __rtruediv__(self,b):return I.v(b)*self.reciprocal()
    def exp(self):return I(E(self.lo)[0],E(self.hi)[1])
    def log(self):
        assert self.lo>0
        return I(log_bounds(self.lo)[0],log_bounds(self.hi)[1])

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def h(x):return F(x['hi'])
def need(x,m):
    if not x:raise RuntimeError(m)

@lru_cache(None)
def finite_histogram(path,budget):
    rows=defaultdict(lambda:[0,0,0,0])
    for z in csv.DictReader(Path(path).open()):
        if int(z['budget_id'])!=budget:continue
        key=int(z['part_id']),int(z['price_bucket']);r=rows[key]
        r[0]+=int(z['blocks'])
        for j in range(2,5):r[j-1]+=int(z['w'+str(j)+'_2pow95'])
    return rows

def analytic_charge(X,Y,a,target,detail):
    cells=detail['cells'];s=F(detail['degree'],2);k=s-1
    lx=I(*log_bounds(F(X)));ly=I(*log_bounds(F(Y)));delta=(ly-lx)/cells
    ns=[None]*cells
    for run in detail['runs']:
        for j in range(run['first_cell'],run['last_cell']+1):
            need(ns[j] is None,'Repeated analytic cell');ns[j]=run['prime_count']
    need(all(n is not None and n>=1 for n in ns),'Missing analytic cells')
    restart=I(0);main=I(0);jump=I(0);initial=None;previous=None
    for j,n in enumerate(ns):
        v0=lx+j*delta;v1=lx+(j+1)*delta
        need(n*v1.hi<=target,'Analytic actual product budget')
        price=(2*a*n*v1).exp();g=price/n
        restart+=price*(-s*v0).exp()
        if k==0:integral=(v1/v0).log()
        else:
            width=v1-v0;z=(-k*v0).exp();ratio=(-k*width).exp()
            mass=z*(1-ratio)/k;first=z*(1-(1+k*width)*ratio)/(k*k)
            need(mass.lo>=0 and first.lo>=0,'Positive moment')
            integral=mass/v0+(1/v1-1/v0)*first/width
        main+=g*integral
        boundary=(-k*v0).exp()/v0
        if previous is None:initial=g*boundary
        else:
            diff=g-previous;jump+=I(max(F(0),diff.lo),max(F(0),diff.hi))*boundary
        previous=g
    eps=F(2411,5000000)/lx
    result=restart+(F(1,2)+eps)*main+2*eps*(initial+jump)
    need(result.hi<=h(detail['charge']),'Analytic independent upper exceeds claimed charge')
    return result.hi

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--source',type=Path,required=True);ap.add_argument('--evidence',type=Path,required=True);ap.add_argument('--budget-id',type=int,required=True);ap.add_argument('--output',type=Path,required=True);args=ap.parse_args()
    here=Path(__file__).resolve().parent;target=here.parent/'item06';root=here.parents[2]
    data=json.loads(args.source.read_text());ev=json.loads(args.evidence.read_text())
    for path,digest in ev['source_sha256_manifest'].items():need(sha(root/path)==digest,'Price dependency changed: '+path)
    meta=json.loads((target/'exact_block_inputs.json').read_text());review=json.loads((here/'exact_block_fresh_replay_review.json').read_text())
    need(review['status']=='PASS_SOURCE_REVIEWED_FRESH_EXACT_BLOCK_REPLAY','Exact histogram not reviewed')
    need(review['histogram_sha256']==sha(target/'exact_block_histogram.csv'),'Exact histogram changed')
    portfolio=next(z for z in ev['portfolios'] if z['budget_id']==args.budget_id)
    budget=meta['budgets'][args.budget_id];integer=budget['budget_integer_2pow40'];Lstar=F(budget['budget']);a=F(data['a']);L=F(data['middle']['length'])
    need(Lstar<=L and F(portfolio['a'])==a and F(portfolio['actual_partition_budget'])==Lstar,'Actual local budget')
    cuts=meta['mandatory_cuts'];parts=list(zip(cuts,cuts[1:]));Q=data['middle']['Q']
    need(Q in cuts,'Initial boundary missing from exact partition')
    hist=finite_histogram(str(target/'exact_block_histogram.csv'),args.budget_id)
    prices={k:E(F(2*a*integer*k,2**56))[1] for k in sorted({k for p,k in hist})}
    finite=defaultdict(lambda:[F(0),F(0),F(0)])
    for (p,k),r in hist.items():
        for j in range(3):finite[p][j]+=prices[k]*F(r[j+1],2**95)
    sums={key:F(0) for key in ('U0','positive','sharp','variation','S','A')};rows=[]
    need(len(portfolio['bands'])==len(data['middle']['pieces']),'Truncated portfolio')
    for source,band in zip(data['middle']['pieces'],portfolio['bands']):
        X,Y=source['X'],source['Y'];need((X,Y)==(band['X'],band['Y']),'Coefficient band mismatch')
        if X<4800162890:need(X in cuts and min(Y,4800162890) in cuts,'Coefficient boundary not mandatory')
        charges=[sum((finite[j][d] for j,(x,y) in enumerate(parts) if X<=x and y<=min(Y,4800162890)),F(0)) for d in range(3)]
        if Y>4800162890:
            need(len(band['analytic'])==3,'Analytic degree coverage')
            for d,detail in enumerate(band['analytic']):
                need(detail['degree']==d+2,'Wrong analytic degree')
                charges[d]+=analytic_charge(max(X,4800162890),Y,a,Lstar,detail)
        for got,claimed in zip(charges,band['degree_charges']):need(got<=h(claimed),'Total charge exceeds author upper')
        b2,b3,b4=charges;z=source['local'];hi=lambda key:h(z[key])
        vals=dict(U0=hi('U0_2')*b2+hi('U0_3')*b3,positive=hi('positive2')*b2+hi('positive3')*b3,sharp=hi('first_norm3')*b3+hi('collision4')*b4,variation=hi('variation2')*b2+hi('collision4')*b4,S=hi('S2')*b2+hi('S3')*b3+hi('S4')*b4,A=hi('A2')*b2+hi('A3')*b3)
        for key,v in vals.items():need(v<=h(band['charges'][key]),'Band intensity mismatch');sums[key]+=v
        rows.append(dict(X=X,Y=Y,independent_charges=[R.show(z) for z in charges]));print('PASS exact band',X,Y,flush=True)
    for key,v in sums.items():need(v<=h(portfolio['sums'][key]),'Summed intensity mismatch')
    out=dict(status='INDEPENDENT_EXACT_BLOCK_PRICE_PASS',source_sha256=sha(args.source),evidence_sha256=sha(args.evidence),budget_id=args.budget_id,a=str(a),actual_partition_budget=str(Lstar),actual_selected_exponent=str(2*a*Lstar),
        sums_upper={k:str(h(v)) for k,v in portfolio['sums'].items()},rows=rows,
        exact_histogram_review_sha256=sha(here/'exact_block_fresh_replay_review.json'),script_sha256=sha(Path(__file__)),scope='Independent finite histogram prices, analytic fixed-count charges and six middle intensities; exported-source recombination and full record gate separate')
    args.output.write_text(json.dumps(out,indent=2)+'\n');print(out['status'])
if __name__=='__main__':main()
