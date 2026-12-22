#!/usr/bin/env python3
"""Independent fixed middle partition and charge replay from explicit cells.

No item03/item06 numerical implementation is imported. Cell selection is
accepted as a finite design, then coverage, budgets, exact counts and all
positive charge terms are independently checked.
"""
from fractions import Fraction as F
from pathlib import Path
from math import isqrt
from functools import lru_cache
import argparse,csv,hashlib,json
import check_upper_block_charge_review as R
from check_fixed_upper_charge_review import E

@lru_cache(None)
def log_bounds(x):
    x=F(x);assert x>0
    k=x.numerator.bit_length()-x.denominator.bit_length();u=x/(2**k if k>=0 else F(1,2**(-k)))
    while u<1:u*=2;k-=1
    while u>=2:u/=2;k+=1
    z=(u-1)/(u+1);lo=hi=F(0);tl=th=z
    for j in range(64):
        lo=R.down(lo+2*tl/(2*j+1));hi=R.up(hi+2*th/(2*j+1))
        tl=R.down(tl*z*z);th=R.up(th*z*z)
    hi=R.up(hi+2*th/(129*(1-z*z)))
    if k>=0:return R.down(lo+k*R.LN2LO),R.up(hi+k*R.LN2HI)
    return R.down(lo+k*R.LN2HI),R.up(hi+k*R.LN2LO)

@lru_cache(None)
def power_bounds(n,s):
    s=F(s)
    if s.denominator==1:
        x=F(1,n**s.numerator);return x,x
    scale=10**40;k=isqrt(n*scale*scale)
    if k*k<n*scale*scale:k+=1
    ru=F(k,scale);rl=F(n)/ru
    return R.down(1/ru**s.numerator),R.up(1/rl**s.numerator)


def integral_upper(x,y,s):
    lx=log_bounds(F(x));ly=log_bounds(F(y))
    if s==1:return log_bounds(ly[1]/lx[0])[1]
    k=s-1
    return R.up((power_bounds(x,k)[1]-power_bounds(y,k)[0])/(k*lx[0]))


def main():
    ap=argparse.ArgumentParser();ap.add_argument('--source',type=Path,required=True);ap.add_argument('--evidence',type=Path,required=True);ap.add_argument('--output',type=Path,required=True);args=ap.parse_args()
    data=json.loads(args.source.read_text());ev=json.loads(args.evidence.read_text());sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();sourcehash=sha(args.source)
    assert ev['output_sha256']==sourcehash
    proof=data['fixed_cardinality_middle'];counts=Path(proof['count_file']);assert sha(counts)==proof['count_sha256']==ev['count_sha256']
    table=[(int(r['lo']),int(r['hi']),int(r['class3'])) for r in csv.DictReader(counts.open())]
    stop=4800162890;assert table[0][0]==2 and table[-1][1]==stop
    assert all(a[1]==b[0] for a,b in zip(table,table[1:]))
    a=F(data['a']);L=F(data['middle']['length']);sums={k:F(0) for k in ('U0','positive','sharp','variation','S','A')};results=[]
    assert len(ev['bands'])==len(data['middle']['pieces'])
    for row,band in zip(data['middle']['pieces'],ev['bands']):
        X,Y=row['X'],row['Y'];assert (X,Y)==(band['X'],band['Y'])
        cells=[];last=X
        for z in band['cells']:
            x,y,n=z['X'],z['Y'],z['n'];assert x==last and x<y and x%2==0 and y%2==0 and n>=1;last=y
            lu=F(z['log_product_upper'])/n
            assert log_bounds(F(y))[1]<=lu and n*lu<=L and 2*a*n*lu<=1
            lo,hi=E(2*a*n*lu);pl,pu=F(z['price_lower']),F(z['price_upper'])
            assert pl<=lo<=hi<=pu
            gl,gu=F(z['g_lower']),F(z['g_upper']);assert gl==pl/n and gu==pu/n
            cells.append((x,y,n,pl,pu,gl,gu))
        assert last==Y and all(z[1]<=stop or z[0]>=stop for z in cells)
        charges=[];checks=[]
        for index,s in enumerate((F(1),F(3,2),F(2))):
            restart=sum((z[4]*power_bounds(z[0],s)[1] for z in cells),F(0));finite=F(0)
            for lo,hi,num in table:
                if hi<=X or lo>=min(Y,stop) or not num:continue
                gs=[z[6] for z in cells if z[0]<min(hi,stop) and z[1]>lo]
                if gs:finite+=num*max(gs)*power_bounds(max(X,lo),s)[1]
            analytic=[z for z in cells if z[0]>=stop];main=end=jump=F(0)
            if analytic:
                eps=F(2411,5000000)/log_bounds(F(analytic[0][0]))[0]
                main=(F(1,2)+eps)*sum((z[6]*integral_upper(z[0],z[1],s) for z in analytic),F(0))
                def bdy(x):return power_bounds(x,s-1)[1]/log_bounds(F(x))[0]
                end=2*eps*analytic[0][6]*bdy(analytic[0][0])
                jump=2*eps*sum((max(F(0),right[6]-left[5])*bdy(right[0]) for left,right in zip(analytic,analytic[1:])),F(0))
            new=R.up(restart+finite+main+end+jump);claimed=F(row['degree_charges'][index]['hi'])
            assert new<=claimed,(X,s,R.show(new),str(claimed))
            assert claimed==F(band['charges'][index]['charge'])
            charges.append(claimed);checks.append(dict(s=str(s),independent_upper=R.show(new),claimed_upper=str(claimed)))
        b2,b3,b4=charges;z=row['local'];h=lambda k:F(z[k]['hi'])
        vals=dict(U0=h('U0_2')*b2+h('U0_3')*b3,positive=h('positive2')*b2+h('positive3')*b3,sharp=h('first_norm3')*b3+h('collision4')*b4,variation=h('variation2')*b2+h('collision4')*b4,S=h('S2')*b2+h('S3')*b3+h('S4')*b4,A=h('A2')*b2+h('A3')*b3)
        for key,value in vals.items():
            assert value<=F(row['charges'][key]['hi']);sums[key]+=F(row['charges'][key]['hi'])
        results.append(dict(X=X,Y=Y,cells=len(cells),charges=checks));print('PASS band',X,Y,flush=True)
    for key,value in sums.items():assert value<=F(data['middle'][key]['hi'])
    mid=data['middle'];hi=lambda obj:F(obj['hi'])
    first=R.up(hi(mid['sharp'])*E(hi(mid['positive'])+hi(mid['variation']))[1])
    envelope=R.up(E(hi(mid['U0']))[1]+hi(mid['sharp'])*E(hi(mid['U0'])+hi(mid['variation']))[1])
    assert first<=hi(mid['first_stage_loss'])==hi(data['costs']['first_stage'])
    assert envelope<=hi(mid['reserved_envelope'])
    assert hi(mid['S'])+hi(data['upper']['S'])+hi(data['prefix']['exception_charge'])<=hi(data['S'])
    assert hi(mid['A'])+hi(data['upper']['A'])<=hi(data['A'])
    source_end=sha(args.source);assert source_end==sourcehash,'Source changed during audit'
    out=dict(status='INDEPENDENT_FIXED_MIDDLE_PARTITION_AND_CHARGE_PASS',source_sha256=sourcehash,evidence_sha256=sha(args.evidence),count_sha256=sha(counts),script_sha256=sha(Path(__file__)),bands=results,total_cells=sum(z['cells'] for z in results),scope='Explicit cells, chosen sufficient prices, exact-bin/BMOR charges and all six intensities independently checked; local uniform count-domain and integrated theorem gates remain')
    args.output.write_text(json.dumps(out,indent=2)+'\n');print(out['status'],out['total_cells'])

if __name__=='__main__':main()
