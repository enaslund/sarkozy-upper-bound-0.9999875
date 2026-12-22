#!/usr/bin/env python3
"""Positive-background restoration on explicit piece data.

All arithmetic that feeds a certificate is outward interval arithmetic.
This module does not modify or regenerate the completed October 24 proof.
The legacy_adapter is a reproducible test input, not a restriction on Q.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement
from math import factorial, prod
from pathlib import Path
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT/'research/push_2026_10_24/tools'))
from prime_envelope import I, exp
from piece_restoration import inputs as old_inputs


def maximum(*values):
    values = [I(x) for x in values]
    return I(max(x.lo for x in values), max(x.hi for x in values))


def restore(C, h, M, chi):
    """A lower-usable interval for the restoration formula, also at ell<=0.

    The positive-part operation on ell handles a sign straddle safely.
    The formula is used only in the source regime 0<=ell<=C/2.
    """
    C, h, M, chi = map(I, (C, h, M, chi))
    ell = maximum(0, 1-(C-1)*h)
    assert C.lo >= 1 and M.lo >= 1 and chi.lo >= 0
    assert ell.hi <= (C/2).lo
    if ell.hi == 0:
        return I(0)
    if chi.hi == 0:
        return ell
    root = 2*ell**2/(2*ell+C*chi+
        (chi*(4*ell*(C-ell)+C**2*chi)).sqrt())
    return maximum(0, ell/M, ell-C*chi.sqrt()/2, root)


class Restoration:
    """Rows carry physical lower data separately from assigned upper prices.

    Required fields: X,h,M,chi,H,vD,kf,ke,eps,starts. For variance pricing
    the caller also supplies f,e,sf,se. C may be an interval or exact cap.
    """
    def __init__(self, rows, C, R):
        self.rows = [{k:(int(v) if k == 'X' else F(v))
                      for k,v in row.items()} for row in rows]
        self.C, self.R = I(C), I(R)
        self.cf = [row['vD']/((1+row['h'])*row['H']) for row in self.rows]
        self.ce = [row['vD']/(1+row['h']) for row in self.rows]

    @lru_cache(maxsize=None)
    def data(self, multiset):
        assert tuple(sorted(multiset)) == multiset and multiset
        r = [self.rows[i] for i in multiset]
        h = prod(1+x['h'] for x in r)-1
        chi = prod(1+x['chi'] for x in r)-1
        eta = prod(1+x['eps'] for x in r)-1
        M = prod(x['M'] for x in r)
        C = self.C**len(r)
        ell = restore(C, h, M, chi)
        return dict(ell=ell, C=C, eta=eta,
                    kf=max(x['kf'] for x in r), ke=max(x['ke'] for x in r))

    def multisets(self, degrees):
        for degree in degrees:
            yield from combinations_with_replacement(range(len(self.rows)), degree)

    def choice_weight(self, selected, background, coefficients):
        """Lower reciprocal mass of unordered, distinct background choices."""
        counts = Counter(selected)
        value = F(1)
        for i, multiplicity in Counter(background).items():
            row = self.rows[i]
            value *= coefficients[i]**multiplicity/factorial(multiplicity)
            for j in range(multiplicity):
                value *= max(F(0), row['starts']-F(counts[i]+j,row['X']))
        return value

    def base_gain(self, selected, family, aligned=False):
        d = self.data(selected)
        if family == 'F':
            return (d['ell']/d['C']-d['kf'])/(1-d['kf'])
        assert family == 'E'
        divisor = 1 if aligned else 2**(len(selected)-1)
        return (d['ell']/(divisor*d['C'])-d['eta']-d['ke'])/(1-d['ke'])

    def background_extra(self, selected, family, background_degrees=(1,2),
                         aligned=False):
        """Common-orientation F or full-cube E background gains.

        aligned=True for E keeps exactly two common orientations on the
        entire selected+background set. It deliberately does not claim
        all independently oriented E backgrounds.
        """
        d = self.data(selected)
        kappa = d['kf' if family == 'F' else 'ke']
        coefficients = self.cf if family == 'F' else self.ce
        total = I(0)
        for background in self.multisets(background_degrees):
            w = self.choice_weight(selected, background, coefficients)
            if not w:
                continue
            joint = self.data(tuple(sorted(selected+background)))
            Cr = self.C**len(background)
            if family == 'F':
                credit = maximum(0, joint['ell']/d['C']-kappa*Cr)/(1-kappa)
            elif aligned:
                credit = maximum(0, joint['ell']/d['C']-
                                 Cr*(joint['eta']+kappa))/(1-kappa)
            else:
                credit = 2**len(background)*maximum(0,
                    joint['ell']/(2**(len(selected)+len(background)-1)*d['C'])
                    -Cr*(joint['eta']+kappa))/(1-kappa)
            total += w*credit
        return total

    def gain(self, selected, family, background_degrees=(), aligned=False):
        base = self.base_gain(selected, family, aligned)
        extra = (self.background_extra(selected,family,background_degrees,aligned)
                 if background_degrees else I(0))
        return maximum(0,base+extra-self.R)


def legacy_adapter(a):
    """Completed theorem's 24 exact pieces, freshly restored at a."""
    a = F(a)
    t = exp(2*(a-F(441,625000))*F(78125,108))
    C0, rows = old_inputs()
    R = I('.000115298174')*t*exp((t-1)*(I('.70151833')+I('1.40293840')))
    return Restoration(rows,t*C0,R), t
