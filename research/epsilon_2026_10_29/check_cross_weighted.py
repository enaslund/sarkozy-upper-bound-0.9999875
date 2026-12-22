#!/usr/bin/env python3
"""Independent graph, binomial-count, root, scaling and normalization review.

Does not import the new author provider. Fraction intervals and binomial
count formulas reconstruct every new root bound and all32550 inequalities.
"""
from fractions import Fraction as F
from pathlib import Path
from math import comb,ceil,isqrt
from copy import deepcopy
import argparse,hashlib,json,sys
from review_interval import I,enc
ROOT=Path(__file__).resolve().parents[2]
HERE=Path(__file__).resolve().parent
SOURCE=ROOT/'research/four_routes_2026_10_26/folded_states/upper_neumann_refined.json'
ROOTS=ROOT/'research/continuation_2026_10_24/upper_arithmetic/fractional_roots.json'
sys.path.insert(0, str(ROOT / 'certificates/root_caps'))
import geometry as V


def reconstruct(source):
    roots={int(z['p']):z['root']for z in json.loads(ROOTS.read_text())['rows']}
    degree_lists={}
    for name in ('LL20','LL22'):
        g = V.Root(name)
        degrees = g.inner_degree
        assert len(degrees) == 36
        assert sorted(degrees)==([8]*12+[10]*24 if name=='LL20'else [10]*36)
        degree_lists[name]=degrees
    rows=[]
    for oldrow in source['rows']:
        p=int(oldrow['X']);r=I(F(1,p)).sqrt()
        h=F(1);d=F(oldrow['inputs']['L']['d']);cap=F(oldrow['reserved_state_caps']['LL']);evs={}
        if p<2**52:
            rho={}
            for t in range(11):
                a=sum(comb(t,k)*(k-1 if k%2 else k-2)for k in range(2,t+1))
                b=sum(comb(t,k)for k in range(2,t+1,2))
                error=a*r+F(b+36*2**t,p);assert error.hi<1
                rho[t]=(1+error)/(1-error)
            for name,ev in oldrow['even_root_evidence'].items():
                assert ev['common_factor_removed']and int(ev['p'])==p
                primitive=oldrow.get('roots',roots.get(p))[name]
                full=I(1)
                for t in degree_lists[name]:full*=rho[t]
                edges=sum(degree_lists[name])//2;top,left=divmod(edges,10)
                # Convex degree majorization with at most34 integrated
                # vertices. Include rho_0 for every padded zero degree.
                H=rho[10]**top*rho[left]*rho[0]**(33-top)
                div=full*full/H;assert div.lo>1
                iv=lambda z:I(F(z['hi']))
                N=iv(ev['nonstar'])/div;eps=iv(primitive['zstar'])+N+iv(primitive['collision'])
                assert eps.hi<1
                g=(F(primitive['gstar'])+(N+iv(primitive['collision'])+iv(primitive['rank_one'])+iv(primitive['soft']))/r)/(1-eps)
                bound=g*F(ev['d'])/F(ev['g']);nd=F(ceil(bound.hi*10**6),10**6)
                evs[name]=dict(divisor=div,g=g,block=bound,d=nd)
            nd=max(evs['LL20']['d'],F(oldrow['reserved_inputs']['L']['d']));nc=evs['LL22']['d']
            proposal=max(nd/F(oldrow['weights']['LD']),nd/F(oldrow['weights']['DL']),nc/F(oldrow['reserved_weights']['LL']))
            proposal=F(ceil(proposal*10**12),10**12)
            if proposal<1:h,d,cap=proposal,nd,nc
        row=deepcopy(oldrow)
        row['inputs']['L']['d']=str(d)
        for field in ('reserved_caps','reserved_state_caps'):row[field]['LL']=str(cap)
        for state in row['weights']:
            if state!='LL':row['weights'][state]=str(h*F(row['weights'][state]))
            row['reserved_weights'][state]=str(h*F(row['reserved_weights'][state]))
        for poly in row['comparison'].values():
            for key in poly:poly[key]=str(h*F(poly[key]))
        gates=0
        for key,parameters in [('weights','inputs'),('reserved_weights','reserved_inputs')]:
            weights={s:F(z)for s,z in row[key].items()}
            for axis in (0,1):
                for other in 'LDSRC':
                    field='L'if other=='L'else('F'if other=='D'else'E')
                    c={s:F(z)for s,z in row[parameters][field].items()}
                    z=[weights[t+other if axis==0 else other+t]for t in 'LDSRC']
                    assert z[1]>=c['d']*z[0]and z[2]>=c['M']*z[1]
                    assert z[3]>=c['f']*z[1]+c['h']*z[2]and z[4]*z[2]>=z[3]**2;gates+=4
        for state in row['weights']:
            assert F(row['reserved_weights'][state])>=F(row['weights'][state])*F(row['reserved_state_caps'][state]);gates+=1
        y=int(row['Y']);grid=10**60;radial=F(isqrt(y*grid*grid)//y,grid)
        assert y*radial**2<=1<y*(radial+F(1,grid))**2
        deg=dict(zip('LDSRC',(0,1,1,2,3)));mult=dict(zip('LDSRC',(1,3,2,6,2)))
        Z=F(0)
        for state in row['weights']:
            j=sum(deg[s]for s in state);m=mult[state[0]]*mult[state[1]]
            Z+=m*(F(row['weights'][state])*radial**j+F(row['reserved_weights'][state])*radial**(j+1))
        factor=F(ceil(F(10**30)/Z),10**30)
        assert gates==105 and F(row['weights']['LL'])==1 and Z>=1 and 0<factor<=1
        rows.append(dict(X=p,h=h,d=d,cap=cap,roots=evs,gates=gates,factor=factor))
    return rows


def run(author):
    source=json.loads(SOURCE.read_text());rows=reconstruct(source);saved=json.loads(author.read_text())
    assert len(rows)==len(saved['rows'])==310
    for row,other in zip(rows,saved['rows']):
        assert row['X']==int(other['X'])
        for k in ('h','d','cap'):assert row[k]==F(other[k]),(row['X'],k)
        assert row['factor']==F(other['normalizer']['factor'])
        for name,ev in row['roots'].items():
            assert ev['d']==F(other['roots'][name]['d'])
            for key in ('g','block','divisor'):
                z=other['roots'][name][key]
                assert abs(ev[key].hi-F(z['hi']))<F(1,10**35)
    paths=[Path(__file__),HERE/'review_interval.py',Path(V.__file__),SOURCE,ROOTS,author]
    return dict(status='PASS_INDEPENDENT_CROSS_WEIGHTED_ROOTS',changed=sum(z['h']<1 for z in rows),
        completion_checks=sum(z['gates']for z in rows),rows=rows,
        source_sha256={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest()for p in paths})


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--author',type=Path,required=True)
    p.add_argument('--output',type=Path,required=True);a=p.parse_args();data=run(a.author.resolve())
    a.output.write_text(json.dumps(enc(data),indent=2)+'\n');print(data['status'],data['changed'],data['completion_checks'])
