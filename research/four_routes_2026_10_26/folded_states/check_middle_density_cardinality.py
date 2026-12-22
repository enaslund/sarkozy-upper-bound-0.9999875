#!/usr/bin/env python3
"""Exact stronger OTHER-packet moment gate using existing piece endpoints.

No prime partition changes: every block lies inside its original piece.
Use its maximum possible cardinality and largest prime together, instead
of independently replacing all block products by exp570.
"""
from pathlib import Path
from fractions import Fraction as F
from math import isqrt,ceil
import sys,json,hashlib
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2]
COORD=HERE.parent/'coordinator_review'
sys.path.insert(0,str(COORD))
from check_completed_block_moments import exp_bounds
SOURCE=ROOT/'research/push_2026_10_25/global/refined_L570_source.json'

def up(x,scale=10**15):return F(ceil(x*scale),scale)
def down(x,scale=10**15):return F((x*scale).numerator//(x*scale).denominator,scale)
def logbounds(n):
    k=n.bit_length()-1;x=F(n,2**k)
    def series(z):
        total=F(0);term=z
        for j in range(50):total+=2*term/(2*j+1);term*=z*z
        return total,total+2*term/(101*(1-z*z))
    a,b=series(F(1,3));c,d=series((x-1)/(x+1))
    return down(k*a+c),up(k*b+d)

def main():
    theta=F(634,625);kappa=11*theta/12;scale=10**60;rows=[]
    for piece in json.loads(SOURCE.read_text())['middle']['pieces']:
        x=int(piece['X']);y=int(piece['Y']);l=piece['local'];w={k:F(v)for k,v in l['weights'].items()}
        lxlo,lxhi=logbounds(x);lylo,lyhi=logbounds(y)
        n=570//lxlo
        assert (n+1)*lxlo>570
        L=min(F(570),n*lyhi)
        r=F(scale,isqrt(x*scale**2));q=r*r
        f=F(l['rows']['1']['f']['hi']);h=F(l['rows']['1']['h']['hi'])
        qx=F(1,x);rx=F(1,isqrt(x))
        gS=20/((1-2*qx)*(1-3*qx))+4/(1-2*qx)+2/(1-qx)
        gA=4*(1+8*rx)/((1-2*qx)*(1-3*qx))+2/(1-qx)
        gs=6*w['vR']+2*w['vD']*(f+h)+w['R']*gS*r
        ga=w['R']*gA
        bs=2*w['vC']*r+2*w['C']*r*r/(1-q)**2
        ba=2*w['C']*r/(1-q)
        ts=bs/(gs+bs);ta=ba/(ga+ba)
        _,etop=exp_bounds(L*(theta-1),100)
        ebottom,_=exp_bounds(L*(1-kappa),100)
        # Divide both Bregman functions by Q; retain a conservative
        # numerator exp(L*(theta-1))-1 and discard +(1-kappa)/Q below.
        C=up((etop-1)/(kappa-1/ebottom))
        gateS=up(ts*(1+C));gateA=up(ta*(1+C));assert max(gateS,gateA)<1
        rows.append(dict(X=x,Y=y,cardinality_upper=int(n),log_X_lower=str(lxlo),
            log_Y_upper=str(lyhi),block_log_upper=str(L),scalar_C_upper=str(C),
            symmetric_bad_fraction_upper=str(ts),skew_bad_fraction_upper=str(ta),
            symmetric_gate_upper=str(gateS),skew_gate_upper=str(gateA)))
    worst=max(rows,key=lambda z:max(F(z['symmetric_gate_upper']),F(z['skew_gate_upper'])))
    margin=F(1,825)-F(9,10000)-F(1,1000)*(theta-1)/(2-theta)
    assert margin>0
    out=dict(status='PASS_EXACT_MIDDLE_DENSITY_634_625',theta=str(theta),
        field_norm=str(12/theta),physical_norm=str(72/theta),good_field_norm=11,
        pieces=rows,worst_piece_X=worst['X'],worst_gate_upper=max(worst['symmetric_gate_upper'],worst['skew_gate_upper'],key=F),
        analytic_error_margin=str(margin),
        scope='Grouped OTHER symmetric/skew packets with actual C2 and G repairs; existing33 pieces and block partitions unchanged. Other selected catalogs independently permit theta<=1.02 or more.',
        source_sha256={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest()for p in [SOURCE,Path(__file__),COORD/'check_completed_block_moments.py']})
    (HERE/'middle_density_cardinality.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out['status'],out['theta'],out['worst_piece_X'],float(F(out['worst_gate_upper'])),out['analytic_error_margin'])
if __name__=='__main__':main()
