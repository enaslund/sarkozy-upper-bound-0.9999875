# A finite fixed-reference chamber price for the 39-trace law

The law is precisely `COHERENT_39_ALL_CUTS.md`: multiply the old
mass-one physical root by

\[
 w=\eta+(1+tH)^2,\qquad \eta=1/100,\quad t=12/5,
 \quad H=\sum_{D\in\mathcal D}c_DH_D,
\]

where the 39 collected coefficients are `+1/15` or `-1/15`.
This note prices its chamber operator on the **old fixed uniform
induced half**. No inverse new-marginal factor is used. The layer
certificate and native completion are separate.

Put `q=1/p`, `r=sqrt(q)`, and assume `p>=2^40`, `p=3 mod4`.
Use the authenticated rectangle notation and scalar inputs of
`FINITE_PAIR_GAP_CHAMBER.md` and the frozen finite pair-square proof:

\[
 A=a\otimes1+r(\sqrt{30}Zv^*+2we^*)+E,
 \quad \|E\|\le N,\quad K_{\rm soft}=T[A,A].
\]

Let `a_plus` bound `a` pointwise and `a2` bound its L2 norm. Its row
and column squared norms are at most `256 a_plus`. Write

\[
 \theta=(1-q)(1-3q)(1-7q),\quad h=(1-4q)(1-5q),
 \quad D_6=16/(\theta h).
\]

The actual half compression costs at most `1/h`; its leading feature
coefficients are unchanged. Let `N0,D,eps,chi` be the authenticated raw
old nonstar bound, positive collision majorant, scalar-normalizer error
and normalized old marginal variance. The raw old mass is at least
`1-eps`.

## Exact coefficient accounting and the full square

The dictionary has twelve degree-six, twenty-four degree-seven and
three degree-eight supports. The even-degree Weil bound is
`(d-2)r+q`, while the odd-degree bound is `(d-1)r`. Consequently

\[
 |H|\le B_H=14+r
\]

on twelve distinct labels. Its coefficient absolute mass is `13/5`,
and its diagonal variance is `sigma=13/75`.

For each ordered score pair on the off-diagonal auxiliary space,
choose the cheaper valid core-output or private-input Cauchy--Schwarz
factorization in `COHERENT_RECTANGLE_COVARIANCE.md`. A different-support
core map costs `4q/sqrt(theta)` and an equal-support map costs twice
that. The private costs are `q/sqrt(1-q)` and twice that. Exact counting
gives core costs `804*16+56*32+41*64=17280`, and private costs
`240*2+196*4+184=1448`, before division by225. Thus the off-diagonal
operator price is

\[
 256a_+q\left\{\frac{17280}{225\theta}
                     +\frac{1448}{225(1-q)}\right\}.       \tag{1}
\]

On the auxiliary diagonal collect equal symmetric differences BEFORE
taking absolute values. Every one-sided difference has exactly two
labels. On the actual injective half its trace is exactly `-q`; its
absolute coefficient mass is `4/25` on each side. There is no order-r
one-sided rank. Of the two-sided terms, choose a private raw-star map
on both sides whenever possible; its norm is at most `r`. Otherwise
use core maps, with norm `r` for a singleton and at most
`4r/sqrt(theta)` for a higher support. Their respective weighted costs
are `44/15` and `3712/225`. The remaining sixteen terms, of total
absolute mass `32/225`, are a core singleton against a private
singleton. Their raw trace is `1[x=y]-q`, and the accepting rectangle
vanishes at `x=y`, so each is exactly `-q K_soft`.

Cancelling repeated roots leaves at most twelve holes per ordered
pair. Their positive absolute majorant is
`12*(13/5)^2 q K_soft`. Let `K_nu` denote the unchanged soft kernel
in the fixed induced-half chart, after actual-half compression. Then

\[
 \|K_\nu\odot H^2-\sigma K_\nu\|
 \le E_2/h,                                                   \tag{2}
\]

where the full, uncentered bound is

\[
 E_2=q\left[256a_+\left\{\frac{20992}{225\theta}
             +\frac{2108}{225(1-q)}\right\}
       +\left(\frac{32}{225}+\frac8{25}+\frac{2028}{25}\right)a_2^2\right]
 <26400q.                                                     \tag{3}
\]

The one-sided two-label traces are evaluated only in this induced
half; a core/private coincidence in the independent half can otherwise
produce an extra indicator. No unconditioned full covariance claim is
made. The exact support/cost collection is replayed independently by
`check_coherent39_accounting.py`. In particular (2) is stronger than
a twice-centered asymptotic covariance statement.

## Finite linear products

On the stated domain the inherited positive endpoint bounds imply

\[
 N\le282q,\quad \|a-1\|_2\le4.5r,\quad a_+,a_2,\|Z\|<1.001.
\]

The product proof below keeps all shared auxiliary labels. For a core
support `T` of size at least two, use the exact constant-diagonal
vector `e0=(p1[s=u]-1)/sqrt(p-1)`. The finite higher-star product
calculation of the frozen pair proof extends by replacing its pair
support by `T`. For `S!=T`, its three input pieces have bounds

\[
 o=\sqrt{D_{|S\cup T|}},\quad
 d=\frac{1+|S\cap T|r+b_{|S|}+b_{|T|}}{\sqrt{1-2q}},\quad
 e=\frac{b_{|S\triangle T|}+|S\cap T|q+b_{|S|}b_{|T|}}
          {r\sqrt{1-q}},                                    \tag{4}
\]

with `b1=0,b2=q,b3=2r,b4=2r+q` and
`D2=2/(1-q), D3=4/[(1-q)(1-3q)], D4=16/theta`.
For `S=T`, double `o`, omit `e`, and remove the constant image
`1/[r sqrt(1-q)]`; its remaining variation is at most
`(|T|q+b_|T|^2)/[r sqrt(1-q)]`.
The orthogonal-input square sum in (4), the eleven-star expression
for `Z`, and its four singleton terms give residual bound22 and
large coefficient at most `.259/r`. The corresponding four-singleton
aggregate has product bound9. These deliberately rounded bounds are
uniform on `p>=2^40`; the scalar replay checks them at that endpoint,
and every expression after the indicated powers of r cancel is a
positive increasing majorant in q,r.

There are thirteen pure-core score terms. For each, the full six-class
rectangle expansion gives the following bounds in units of q:

| Class | Bound |
|---|---:|
| rank/rank | 9.1 |
| centered rank/star | 278 |
| star/star, including the entangled double-diagonal contraction | 400 |
| nonstar/rank | 565 |
| nonstar/star | 801 |
| nonstar/nonstar | 1 |
| raw invariant mean contribution | 61 |

Their sum is below2300. The mean contribution uses
`||K_soft-J||<=15r` and `|m_T|/r<=2+r`. The uncentered large rank/star
terms have total norm at most twice3r after weighting all thirteen
coefficients. Only one placement contributes to the row defect.

The other twenty-six terms are mixed, with each half support containing
three or four labels. Their full raw rank/rank error is at most91q:
the invariant weighted-star identity bounds the nonconstant input,
while the constant input has `|m_T|/r<=2+r`. Rank/star costs at most61q
by applying the free core and private raw transforms, with norms at
most `4.001r` and `1.001r`.

For star/star, the `w,v` triple map costs at most6r: fix its evaluated
coordinates and apply a free Paley leaf, whose conditional density is
at most `4/(1-15q)`. The `Z,e` triple map has norm below1.001.
Thus the two cross-arm terms cost at most132q. For equal `Z,v` arms,
the sole exceptional private-singleton placement has constant amplitude
at most `.259` and residual at most24r. Its double constant term is
exactly the evaluation contraction `qQ/(p-1)`; all other placements
have a free private leaf. Their price is below375q. Equal `w,e` arms
have amplitude at most `.501` and residual at most6r, giving26q.

For nonstar/star, the input old-arm/raw-core product is at most1.04
and the output old-arm/raw-private product is at most1.001. Apply E
fiberwise in between, retaining both shared labels. Both placements
therefore cost less than
`2(sqrt30+2)*1.04*1.001*282q<4500q`.
Nonstar/rank has free raw transforms and is below566q; nonstar/nonstar
is below `N^2/r<q`. The mixed total is below6000q.

All constants in this paragraph are bounds for the same shared-label
maps, not products of unrelated operator norms. The two exceptional
contractions and the conditional free-leaf proof are the ones written
in `COHERENT_51_CHAMBERS.md`. Consequently

\[
 \|Q(K_\nu\odot H-H)Q\|\le E_1/h,
 \quad E_1=12500q,\qquad
 \|K_\nu\odot H\|\le(12r+E_1)/h.                    \tag{5}
\]

Indeed `(13*2300+26*6000)/15<12500`. For the last bound, the full raw
score synthesis has norm at most `D6 r/3`, since the coefficient
matrix has absolute row sum at most1/3 and cube star ranges are
orthogonal. This is below5.334r; the retained large rank/star norm
is below6r. The remaining classes are already included in E1.

## Physical collisions, normalization and marginal prices

On ordinary cross-collisions without complete score cancellation,
the positive collision majorant may be multiplied by `B_H` or its
square. Complete cancellation occurs only for the twelve degree-six
terms (at most3! identifications each) and the three degree-eight
terms (at most4!). The positive raw root is bounded by65536, and the
opposite half has density at most D6 relative to six uniform labels.
Thus a common row/column exceptional mass is

\[
 P_* =144\cdot65536 D_6q^3.                                  \tag{6}
\]

Everywhere `|H|<=13/(5r)`. Adding its full exceptional weight to the
ordinary bounded-score charge is conservative. Write `l=13/5` and

\[
 \begin{aligned}
 C_w&=[\eta+(1+tB_H)^2]D
       +P_*[\eta+1+2tl/r+t^2l^2/q],\\
 L&=\frac{(12r+E_1)/h+B_HD+lP_*/r}{1-\epsilon},\\
 V&=\frac{E_2/h+(B_H^2+\sigma)D+(l^2/q+\sigma)P_*}{1-\epsilon}.
 \end{aligned}                                                \tag{7}
\]

Here L bounds the full normalized-old rooted linear operator, and V
bounds the full square difference from `sigma Gamma0`. Put

\[
 s=1+\eta+t^2\sigma=5021/2500,\quad z=s-2tL-t^2V,
 \quad \delta=\frac{s\sqrt\chi+2tL+t^2V}{z}.                  \tag{8}
\]

The actual new scalar mass is at least z, and its marginal variance
relative to the fixed old half is at most `delta^2`.
There is no factor2 from centering: Q is a contraction.

## Leading frame and full fixed-half orders

The general actual-star Gram bounds from `L20_FULL_STAR.md` apply to
all63 nonempty supports. Every off-diagonal entry is at most7r on
this domain, giving `Gamma=1+434r`. The exact39 matrix gate gives
the nontrivial-sector lower coefficient `g*=5413/1000`.
The invariant core and mixed mean bounds are respectively
`16/(theta h)` and
`[1+q/(1-q)+2qr/(1-q)](1+45r+60q)/h`. For the latter factor, enlarge
the core character list to all15 nonempty supports. Each diagonal
is at most1 and each distinct-support entry is at most `3r+4q`
by cancelling repeated roots and retaining their holes. The row sum
is at most `1+42r+56q`, below the displayed bound. Combining this
label Gram with the three private raw-star Gram blocks proves the
stated mean-frame price.
Their coefficient orders are
`-7/100` and `-21/100`. This branch is strictly below the displayed
nontrivial leading price throughout the domain.

Let

\[
 E=sN_0+2tE_1/h+t^2E_2/h+C_w,
 \quad G=\frac{s g_*\Gamma r+E}{(1-\epsilon)z},
 \quad c=\frac{s\sqrt{30}\Gamma r+2tD_6r/3+E}{(1-\epsilon)z}.
\]

The centered operator lies between `-G` and c. Its constant diagonal
is1 and its off-diagonal constant vector has norm at most delta.
The full fixed-half operator therefore obeys

\[
 T\succeq-(G+\delta^2)I,\qquad
 T\preceq\left(1+\frac{\delta^2}{1-c}\right)I.                \tag{9}
\]

The API returns `g=(G+delta^2)/r`, `positive_B=delta^2/[q(1-c)]`,
the variance `delta^2`, and range multiplier
`[eta+(1+t B_H)^2]/eta`. The latter multiplies the old root range;
the scalar normalization cancels in a range ratio.

Every denominator is gated. Uniform endpoint extension follows by
expanding q=r²: the old authenticated scalar majorants are increasing,
all new positive numerator prices divided by their indicated r or q
powers are increasing, and z and `1-c` decrease. In particular the
exceptional terms in `C_w/r` have powers r^5,r^4,r^3; no inverse-power
endpoint assumption is hidden. The same argument applies to
`delta^2/q` and `g`. Exact leading matrix gates are independent of p.

## Independent review and replay

The local-law reviewer independently checked the finite product22 and9
bounds, every pure and mixed linear class, the entangled contractions,
the collected full covariance after induced-half conditioning, the
144 exceptional matchings, and the full normalization/mean-frame/Schur
ledger. That analytical review passed on2026-10-25. The analytic-interface
reviewer separately checked the positive collision union, L,V,z,delta,
the range multiplier and both full fixed-half orders. The coarser mixed
mean-frame bound above incorporates that review's requested clarification.

`check_coherent39_accounting.py` reconstructs the exact dictionary and
finite scalar product gates. `check_finite_coherent39_chamber.py` does
not import the producer: it assembles an independent ledger normalized
by r and q, using only the authenticated inherited scalar inputs.
The fresh replay passed all nine dyadic endpoints from2^40 through2^48
and all63 exported-field comparisons against the author. Both sources
and their proof inputs are recorded in the accompanying JSON reports.
These checks certify the chamber interface; native construction and
the full exponent remain separate obligations.
