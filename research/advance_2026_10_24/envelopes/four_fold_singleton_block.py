#!/usr/bin/env python3
"""Exact full four-F singleton-algebra envelope with integer PSD factors."""
from fractions import Fraction as F
from itertools import product,permutations
from math import ceil,prod
from pathlib import Path
import argparse,json,sys
sys.dont_write_bytecode=True
from envelope_domain import feature_bounds
from three_fold_singleton_block import integer_gram_gate,propose_gram


class FourFoldBlock:
    def __init__(self,Q,t):
        self.Q=int(Q);self.t=F(t);f=feature_bounds(Q);self.rho=F(f['rho_pair'])
        self.eta=2*self.rho/(1-self.rho**2);self.frame=F(f['Gamma_F'])**4
        self.labels=list(product(range(5),repeat=4));self.ix={a:i for i,a in enumerate(self.labels)}
        self.entries=[(i,j)for i,a in enumerate(self.labels)for j,b in enumerate(self.labels)if i<=j and
             all((u<3 and v<3)or u==v for u,v in zip(a,b))]
        inv={v:i for i,v in enumerate(self.entries)};todo=set(range(len(self.entries)));self.groups=[]
        while todo:
            pos=min(todo);i,j=self.entries[pos];a,b=self.labels[i],self.labels[j]
            orbit={inv[tuple(sorted((self.ix[tuple(a[k]for k in p)],self.ix[tuple(b[k]for k in p)])))]for p in permutations(range(4))}
            self.groups.append(tuple(sorted(orbit)));todo-=orbit
        blocks={}
        for i,a in enumerate(self.labels):blocks.setdefault(tuple(v if v>=3 else -1 for v in a),[]).append(i)
        representative={}
        for key,ids in blocks.items():representative.setdefault(tuple(sorted(key)),ids)
        self.blocks=list(representative.values());self.all_blocks=list(blocks.values())
        self.active=[i for i,a in enumerate(self.labels)if 4 not in a]
        self.ref=[self.ix[tuple((2,1,0,4,3)[v]for v in a)]for a in self.labels]

    def matrix(self,weights):
        out={}
        for group,w in zip(self.groups,map(F,weights)):
            if not w:continue
            for pos in group:
                i,j=self.entries[pos];out[i,j]=out[j,i]=w
        return out

    def augment(self,D):
        out=dict(D)
        for axis in range(4):
            new=dict(out)
            for(i,j),w in out.items():
                a,b=self.labels[i],self.labels[j]
                if a[axis]!=b[axis]or a[axis]<3:continue
                for leaf in((1,2)if a[axis]==3 else(0,1)):
                    x=list(a);y=list(b);x[axis]=y[axis]=leaf
                    key=self.ix[tuple(x)],self.ix[tuple(y)]
                    new[key]=new.get(key,F(0))+self.eta*w
            out=new
        return out

    def first(self,D):
        A=self.augment(D);keys=set(A)|{(self.ref[i],self.ref[j])for i,j in A}
        return {(i,j):(A.get((i,j),F(0))+A.get((self.ref[i],self.ref[j]),F(0)))/2 for i,j in keys}

    def dense(self,D,ids):return [[D.get((i,j),F(0))for j in ids]for i in ids]

    def phase_matrices(self,D):
        base=self.dense(D,self.active);out=[]
        for negatives in(0,1,2):
            stars=[]
            for axis in range(4):
                sign=-1 if axis<negatives else 1
                edge={1:F(-sign),2:-sign*self.t,3:1-self.t}
                stars.append(edge)
            def entry(a,b,k):
                if a==0:return stars[k].get(b,F(0))
                if b==0:return stars[k].get(a,F(0))
                return F(0)
            T=[[prod(entry(a[k],b[k],k)for k in range(4))for b in(self.labels[j]for j in self.active)]
               for a in(self.labels[i]for i in self.active)]
            for sign in(-1,1):out.append([[v+sign*T[i][j]for j,v in enumerate(row)]for i,row in enumerate(base)])
        return out

    def coefficients(self,D):
        rho=self.rho;out={};cache={}
        def terms(i,j):
            if i<3 and j<3:return [(3*i+j,F(1)),(11,F(-1))]
            a,b=(1,2)if i==3 else(0,1)
            return [(9 if i==3 else 10,F(1)),(3*a+a,-1/(1+rho)),(3*b+b,-1/(1+rho)),(11,(1-rho)/(1+rho))]
        for(i,j),w in D.items():
            a,b=self.labels[i],self.labels[j]
            key=tuple(sorted(zip(a,b)))
            if key not in cache:
                row={}
                for choices in product(*(terms(u,v)for u,v in key)):
                    word=tuple(sorted(k for k,v in choices));value=prod(v for k,v in choices)
                    row[word]=row.get(word,F(0))+value
                cache[key]=row
            for word,v in cache[key].items():out[word]=out.get(word,F(0))+w*v
        return {k:v for k,v in out.items()if v}

    def certify(self,weights,cap,phase_grams,positive_grams,norm_grams,*,norm_Q=None):
        weights=list(map(F,weights));assert len(weights)==len(self.groups)
        D=self.matrix(weights);H=self.first(D);cap=F(cap)
        norm_Q=self.Q if norm_Q is None else int(norm_Q)
        if norm_Q==self.Q:reference=H;delta=F(0)
        else:
            old=FourFoldBlock(norm_Q,self.t);reference=old.first(old.matrix(weights))
            rowsums={}
            for key in set(H)|set(reference):
                rowsums[key[0]]=rowsums.get(key[0],F(0))+abs(H.get(key,F(0))-reference.get(key,F(0)))
            delta=max(rowsums.values(),default=F(0))
        assert len(phase_grams)==6 and len(positive_grams)==len(norm_grams)==len(self.blocks)
        for A,g in zip(self.phase_matrices(D),phase_grams):integer_gram_gate(A,g)
        for ids,positive,norm in zip(self.blocks,positive_grams,norm_grams):
            integer_gram_gate(self.dense(D,ids),positive)
            A=self.dense(reference,ids)
            integer_gram_gate([[F(i==j)*cap-v for j,v in enumerate(row)]for i,row in enumerate(A)],norm)
        coefficients=self.coefficients(D);mass=sum(map(abs,coefficients.values()),F(0))
        return dict(status='PASS_EXACT_FOUR_FOLD_SINGLETON_BLOCK',envelope_family='four-fold-singleton-block-higher',
            n=4,m=0,Q=self.Q,t=str(self.t),weights=list(map(str,weights)),F_groups=[list(g)for g in self.groups],
            F_entries=[list(v)for v in self.entries],representative_blocks=self.blocks,
            frame=str(self.frame),unframed_cap=str(cap+delta),norm_source_Q=norm_Q,
            norm_source_cap=str(cap),norm_transport_delta=str(delta),
            kappa=str(self.frame*(cap+delta)),invariant_kappa=str(self.frame*(cap+delta)),
            mass=str(mass),one_cut_invariant_mass=str(mass/8),all_features_centered=True,
            phase_gram_certificates=phase_grams,positive_gram_certificates=positive_grams,norm_gram_certificates=norm_grams)


def certify_probe(probe):
    import numpy as np
    model=FourFoldBlock(probe['Q'],probe['t'])
    assert probe['F_groups']==[list(g)for g in model.groups]and probe['F_entries']==[list(v)for v in model.entries]
    weights=[F(round(v*10**10),10**10)for v in probe['weights']]
    for k,group in enumerate(model.groups):
        i,j=model.entries[group[0]]
        if i==j:weights[k]+=F(1,10**5)
    D=model.matrix(weights);H=model.first(D)
    maximum=max(float(np.linalg.eigvalsh(np.array(model.dense(H,ids),dtype=float))[-1])for ids in model.blocks)
    cap=F(ceil((maximum+1e-6)*10**10),10**10)
    phase=[];positive=[];norm=[]
    for j,A in enumerate(model.phase_matrices(D)):
        phase.append(propose_gram(A));print('PHASE_GRAM',j,flush=True)
    for j,ids in enumerate(model.blocks):
        positive.append(propose_gram(model.dense(D,ids)));A=model.dense(H,ids)
        norm.append(propose_gram([[F(i==k)*cap-v for k,v in enumerate(row)]for i,row in enumerate(A)]))
        print('NORM_GRAM',j,len(ids),flush=True)
    return model.certify(weights,cap,phase,positive,norm)


def recertify(Q,t,row):
    assert F(t)==F(row['t'])and(row['n'],row['m'])==(4,0)
    model=FourFoldBlock(Q,t)
    assert row['F_groups']==[list(g)for g in model.groups]and row['F_entries']==[list(v)for v in model.entries]
    assert row['representative_blocks']==model.blocks
    return model.certify(row['weights'],row.get('norm_source_cap',row['unframed_cap']),row['phase_gram_certificates'],
                         row['positive_gram_certificates'],row['norm_gram_certificates'],
                         norm_Q=row.get('norm_source_Q',row['Q']))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--probe',type=Path,required=True)
    p.add_argument('--output',type=Path,required=True);a=p.parse_args()
    cert=certify_probe(json.loads(a.probe.read_text()));a.output.write_text(json.dumps(cert,indent=2)+'\n')
    print(cert['status'],float(F(cert['kappa'])),float(F(cert['mass'])),flush=True)
