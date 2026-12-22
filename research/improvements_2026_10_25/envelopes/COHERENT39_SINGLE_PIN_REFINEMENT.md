# The coherent score on exactly one surviving collision

This is a separate refinement of the same positive coherent39 law and
parameter. It changes only the negative chamber price. The general
provider's normalizer, positive coefficient, marginal variance, range
ratio and layer price are retained unchanged.

Use the literal root labels0,...,11. At the chosen chamber cut the
output core is{0,1,4,5}, output private pair{2,3}, input core{6,7,10,11}
and input private pair{8,9}. The sixteen core/private cross coincidences
vanish pointwise in the accepting soft kernel. The remaining twenty
pins are the sixteen core/core and four private/private pairs.

## Exact one-pin score identity

Write the score as H=sum_S c_S tau_S/r, with the authenticated39
supports and c_S=+/-1/15. Assume exactly one equality x_a=x_b=u
and all other labels distinct. For each support replace b by a.
If it contains both a and b, delete them both and retain the correction
from chi(t-u)^2=1-1[t=u]. After collecting equal remaining supports R,

    H = (1/r) sum_R d_R tau_R
        - r sum_(S contains a,b) c_S product_(v in S\{a,b}) chi(u-x_v).

This is an exact identity. Every remaining support has at least four
labels, so none is a complete-cancellation spike. The full-uniform
character bounds give

    |tau_R|/r <= |R|-2+r  for even |R|,
    |tau_R|/r <= |R|-1    for odd |R|.

Consequently, with

    b_ab=sum_R |d_R| (|R|-2+1[|R| odd]),
    e_ab=sum_(|R| even)|d_R|+sum_(S contains a,b)|c_S|,

the pointwise bound is |H|<=b_ab+e_ab r. Exact rational collection gives:

| Pins | Count | Bound |
|---|---:|---:|
| (0,10),(0,11),(1,10),(1,11),(4,6),(4,7),(5,6),(5,7) | 8 | 64/5+(8/5)r |
| (0,6),(1,7),(4,10),(5,11),(2,8),(3,9) | 6 | 10+(11/5)r |
| (0,7),(1,6),(4,11),(5,10),(2,9),(3,8) | 6 | 26/3+(31/15)r |

The first bound dominates the other two throughout p>=2^40. Let
Bc,Bs,Bx denote these three displayed bounds. All are smaller than
the retained generic B=14+r on this domain.

## Positive row weights, with the two private types retained

The balanced collision proof in
research/advance_2026_10_24/local/L20_COLLISION_BALANCED.md is used
before the row supremum. Each core incident factor is either0 or4;
the two possible orientations have disjoint supports. Summing the
sixteen core pins therefore gives at most32q times their common
positive extension histogram. Bounding every core score by Bc retains
that exact pointwise argument.

For a fixed output private coordinate b_i, the two input private pins
have the same incident weight K_C(b_i), which is at most16. Exactly
one pin has bound Bs and the other has bound Bx. Summing i=0,1 gives
at most32q for each of these two types. No independence of the two
incident values is assumed. The ordered positive extension histogram
is the same for every private pin. Transposition gives identical
column bounds, because the pin types and the physical score are
symmetric at this chamber cut.

Put

    e2=r+48q, e3=5r+96q, e4=17r+192q,
    L=(1-r-24q)^4(1-6q)^2,
    Ac=32q(1+e3)^2(1+e4)^3/L,
    Ap=32q(1+e2)(1+e3)^2(1+e4)^2/L,
    Am=(1+e4)^6
       [3712q²+81920q³+1245184q⁴+12582912q⁵+67108864q⁶]/L.

The unweighted collision bound is exactly Ac+2Ap+Am. Exactly-one
strata and the multiple-stratum positive completion are disjoint.
On all nonexceptional multiple strata retain B=14+r. On the complete
character-cancellation exception retain the full old positive mass

    P*=144*65536*D6*q³,   ell=13/5,   |H|<=ell/r.

For w(x)=eta+(1+t x)^2, the refined weighted collision price is

    Cpin=Ac w(Bc)+Ap[w(Bs)+w(Bx)]+Am w(B)
          +P*[eta+1+2t ell/r+t²ell²/q].                 (1)

Thus no multiple-pin or spike term is removed. Equation(1) is obtained
by positive row/column bounds and Schur's test; it does not infer an
operator order from entrywise positivity. All twenty pin types are
retained before the maxima above. In particular the private contribution
has two32q classes, not a single64q class with the largest core bound.

## Same-law negative-price substitution

Keep the general provider's s_t, z, delta, E1,E2,N0,epsilon,Gamma and
exact/convex matrix coefficient g_t. Replace only its weighted collision
Cw by Cpin in its negative centered price:

    Epin=s_t N0+2t E1/h+t²E2/h+Cpin,
    gpin=[s_t g_t Gamma r+Epin]/[(1-epsilon)z r]+delta²/r. (2)

Equivalently the old full negative coefficient decreases by
(Cw-Cpin)/[(1-epsilon)z r]. The implementation uses the positive
formula(2), so endpoint monotonicity does not depend on subtracting
two increasing functions. Every numerator after division by r is a
positive polynomial/rational majorant; the old denominator gates and
their endpoint direction are unchanged. The estimate is uniform above
each endpoint p>=2^40 for each fixed certified t.

All other exported fields are copied unchanged from the general
same-law certificate. In particular this module makes no stronger
normalizer, positive, marginal or layer claim. At2^45,t=3337/2048 the
weighted collision coefficient drops from about54432.37q to32175.14q;
the resulting g20 gain is about0.00255. Exact outward values and
independent arithmetic comparisons are in the companion reports.

The independent checker reconstructs all20 collapsed-support
dictionaries and their correction masses, checks the exact identities
over small fields, and separately rebuilds(1)--(2) in r/q-normalized
form. Operator proofs and finite arithmetic evidence remain distinct.

Independent analytical reviews by the local-law and theorem-interface
reviewers both passed. They checked the hole normalization, minimum
collapsed degree, exact20-pin type collection, balanced32q core charge,
the two32q private charges before the row supremum, column symmetry,
multiple/spike allocation, and negative-only same-law substitution.
The independent arithmetic replay checks35 endpoint/parameter cases,
245 exported-field comparisons and210 unchanged same-law fields.
At2^45,t=3337/2048 it gives g20<5.434524687965; the certified improvement
over the preceding same-law price exceeds0.002552263267.
