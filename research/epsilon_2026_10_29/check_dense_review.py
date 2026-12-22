#!/usr/bin/env python3
"""Independent reconstruction of the dense visible matrices and rebates."""
from pathlib import Path
from fractions import Fraction as F
import hashlib,json,sys
from check_soft_upper import matrix_gate,ROOT
from review_interval import I,enc


def incidence(rec,key):
    n=rec['n'];a=[[F(0)for _ in range(n)]for _ in range(n)]
    for u,v in rec[key]:
        if u<n<=v:a[u][v-n]=1
        elif v<n<=u:a[v][u-n]=-1
    return a


def component(rec,beta,tbeta):
    old=incidence(rec,'old');q=incidence(rec,'needed');n=len(old)
    added=[(i,j)for i in range(n)for j in range(n)if q[i][j]and not old[i][j]]
    rows={i for i,j in added};cols={j for i,j in added};a=[r[:]for r in old]
    for i in range(n):
        for j in range(n):
            if q[i][j]:
                assert old[i][j]!=-q[i][j];a[i][j]=q[i][j]
            elif old[i][j]:
                if i in rows or j in cols:a[i][j]*=beta
                elif j in rows or i in cols:a[i][j]*=tbeta
    return old,a


def main(output):
    directory=ROOT/'research/advance_2026_10_24/upper'
    geo=json.loads((directory/'six_query_geometry.json').read_text())['rows']
    twelve=json.loads((ROOT/'research/frontier_2026_10_17/sparse/high72_oneway_geometry.json').read_text())['records']
    q=I(F(1,167*2**40));r=q.sqrt();d=16/(1-10*r-295*q)
    gamma=1+71*((9*r+21*q)**2+q*(d-1)).sqrt()/(1-q);out=[]
    for rec in geo:
        if not(rec['kind']in('LE','EL')and rec['layers']==2 and rec['power']==2 and not rec['accepted']):continue
        if rec['kind']=='LE':
            bs=[F(0),F(1,5),F(2,5),F(1)];ts=[F(1)]*4
            variants=[('I',[F(1,5),F(1,5),F(1,10),F(1,2)],['1.722417','1.712498','1.012148','1.032944']),
                      ('II',[F(v,10**6)for v in(290450,1,233954,475595)],['1.723080','1.711273','1.012050','1.033383'])]
            visible=[i for i,v in enumerate(rec['vertices'][:18])if v[1]in(0,1)]
        else:
            newrec=next(x for x in twelve if x['record']==rec['record'])
            assert set(map(tuple,rec['needed']))<=set(map(tuple,newrec['needed']))
            rec=newrec;bs=[F(7,10)];ts=[F(2,5)]
            variants=[('native',[F(1)],['2.97','2.08','1.503700','1.356555'])]
            visible=[i for i,v in enumerate(rec['vertices'][:18])if v[0]in(0,1)]
        pairs=[component(rec,b,t)for b,t in zip(bs,ts)];old=pairs[0][0];mats=[z[1]for z in pairs]
        restricted=lambda mat:[[mat[i][j]for j in visible]for i in visible]
        for name,weights,caps in variants:
            ks,ka,vs,va=map(F,caps)
            full=matrix_gate(old,old,ks,ka,list(zip(weights,mats)))
            observed=matrix_gate(restricted(old),restricted(old),vs,va,[(w,restricted(m))for w,m in zip(weights,mats)])
            # Restricting the graph drops columns whose star center was
            # hidden. They are zero columns in the visible principal block.
            # Retain them when counting the complete visible dictionary.
            full_visible=[S for S in full if set(S)<=set(visible)]
            assert len(full_visible)+len(visible)==72
            assert len(observed)<=len(full_visible)
            total=18+len(full);assert total==(198 if rec['kind']=='LE'else 282)
            h=((total-72)*q*(d-1)/(1-q)).sqrt()
            rebate=[k-gamma*v-k*(2*gamma.sqrt()*h+h*h)for k,v in[(ks,vs),(ka,va)]]
            targets=('.7102','.6778')if rec['kind']=='LE'else('1.4661','.7233')
            assert all(z.lo>F(t)for z,t in zip(rebate,targets))
            out.append(dict(record=rec['record'],mixture=name,visible=visible,features=total,rebate=rebate))
            print('DENSE_REVIEW',rec['record'],name,'PASS',flush=True)
    assert len(out)==14
    # Every retained block coefficient is >1. The full centered norms are
    # bounded by7r and13r; hence the higher-support cost is at most218q<r.
    assert (218*r).hi<1
    files=[Path(__file__),Path(__file__).with_name('check_soft_upper.py'),Path(__file__).with_name('review_interval.py')]
    output.write_text(json.dumps(enc(dict(status='PASS_INDEPENDENT_DENSE_EMISSION',rows=out,
        source_sha256={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest()for p in files})),indent=2)+'\n')


if __name__=='__main__':main(Path(sys.argv[1]))
