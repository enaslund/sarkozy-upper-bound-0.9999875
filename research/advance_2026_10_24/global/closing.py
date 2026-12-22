#!/usr/bin/env python3
"""Compose newly supplied F interfaces with the frozen complete closing.

This adapter preserves the native reference, E operators, restoration and
upper pricing. Its input raw F ledgers and envelope witnesses must be
proved separately; successful scalar evaluation alone is not a theorem.
"""
from fractions import Fraction as F
from pathlib import Path
import importlib.util
import sys
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
FROZEN=ROOT/'research/continuation_2026_10_24'
sys.path[:0]=[str(FROZEN/'global'),str(FROZEN/'local'),str(FROZEN/'envelopes')]
spec=importlib.util.spec_from_file_location('advance_inherited_closing',FROZEN/'global/closing.py')
legacy=importlib.util.module_from_spec(spec);spec.loader.exec_module(legacy)
I,exp,serial,optimize_index=legacy.I,legacy.exp,legacy.serial,legacy.optimize_index


class Candidate(legacy.Candidate):
    def __init__(self,source,evidence,*,raw,envelopes,law_parameter,
                 upper_file,background_degrees=(1,2),mean_degree=4,
                 higher_variance=True,tail_pool=2**31):
        # Frozen setup supplies the unchanged physical reference and E data.
        super().__init__(source,evidence,root_variant='modular',
            background_degrees=background_degrees,mean_degree=mean_degree,
            upper_file=upper_file,higher_variance=False,tail_pool=tail_pool)
        self.law_parameter=F(law_parameter)
        assert 0<=self.law_parameter<=1
        self.raw=raw
        assert len(raw['rows'])==len(self.rows)
        assert all(int(v['X'])==r['X']for v,r in zip(raw['rows'],self.rows))
        self.raw_rows=[{k:F(v)for k,v in row['prices'].items()}for row in raw['rows']]
        self.totals={k:F(v)for k,v in raw['totals'].items()}
        # All E and other-record quantities must agree with their old values.
        old=legacy.raw_ledgers(source)
        fixed=('GE','BE','LE','RE','SE','other_s','other_a','old_F','old_E','old_SF')
        for newrow,oldrow in zip(raw['rows'],old['rows']):
            for key in fixed:assert F(newrow['prices'][key])==F(oldrow['prices'][key]),key
        for key in fixed:assert self.totals[key]==F(old['totals'][key]),key
        assert self.totals['S_middle']==self.totals['SF']+self.totals['SE']+self.totals['other_s']
        assert self.totals['A_middle']==self.totals['GF']+self.totals['GE']+self.totals['other_a']
        # Discard every inherited F envelope unless explicitly recertified
        # for the new leading star. Unchanged E-only masks remain available.
        self.general={key:row for key,row in self.general.items()if key[0]==0}
        for (n,m),row in envelopes['general'].items():
            if n==0:continue  # Keep the separately proved E-only masks.
            assert n>=1 and m>=0 and n+m>=2 and (n+m)%2==0
            self.general[n,m]=dict(row,n=n,m=m)
        for kind,key in [('FF',(2,0)),('FE',(1,1))]:
            self.general[key]=dict(envelopes['pairs'][kind],n=key[0],m=key[1])
        self.chosen_sides,self.chosen_matching_cap=legacy.chosen_sides(source,self.raw,self.rows)
        assert self.chosen_matching_cap<=self.old_matching+self.totals['matching_increment']
        self.higher_variance=bool(higher_variance)
        if self.higher_variance:assert (4,0)in self.general

    def evaluate(self,a,K=1000000,restoration_anchor=None):
        result=super().evaluate(a,K,restoration_anchor)
        result['law']=dict(family='signed-zero-symmetric',parameter=str(self.law_parameter),
            construction='signed mixture of whole-block repaired positive components')
        result['status']='CONDITIONAL_SIGNED_COMPLETE_SCALAR'
        result['scope']='New signed local and positive-envelope interfaces are separate proof obligations; inherited reference, E prices and scalar composition are unchanged. No theorem follows from this scalar alone.'
        return result
