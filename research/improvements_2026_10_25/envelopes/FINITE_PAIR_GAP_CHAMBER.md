# A finite three-block chamber bound for the existing pair-square law

This note changes the chamber estimate for the unchanged positive law
`mean_j(1+tH_j)^2 Gamma0`, with rational `0≤t≤1`. The layer estimate,
root marginal variance and range, and native completion remain separate.
All old product-map and collision inputs below are those already proved
in `further_2026_10_25/envelopes/FINITE_L20_AVERAGE_SQUARE.md`.

Use the independent half `U⊗V`, rectangle `A=a⊗1+C`, and reducing
spaces of RECTANGULAR_RESIDUAL_GAP.md. Write

\[
 S=\operatorname{span}\{(a/a_2)\otimes1\},\qquad
 P_-=P\ominus S,\qquad R=I-P.
\]

For each of the three pair scores, the raw pair mean is `qr`, so put
`H_j^0=H_j−qr`. With `sigma` from the residual-gap note, the complete
soft weighted kernel is exactly

\[
 W=sK+2tL_0+t^2E,\quad
 K=T[A,A],\quad L_0=K\circ\operatorname{mean}_jH_j^0,
 \quad s=1+2tqr+t^2\sigma.                              \tag{1}
\]

Here `E` is precisely the three-score square residual in that note.
Both centered pair kernels annihilate `a²` after either core-pair
pullback, by the conditional identity (2) there. Consequently

\[
 S L_0 S=S E S=S L_0P_-=S E P_-=0,
 \qquad SWS=s a_2^2 S.                                 \tag{2}
\]

## The negative and complementary diagonal blocks

Use the old finite constants `N, da, delta, a_plus, a_minus, a2,
Gamma, E_L, ell0`, where `a2` is now an upper bound for `||a||2`,
`a_minus≤a` pointwise, `delta=da/√(1−q)`, and

\[
 \|Q L_{\rm soft}Q-rM_{\rm pair}\|\le E_L,\qquad
 \|Q L_{\rm soft}1\|\le\ell_0r+E_L.                    \tag{3}
\]

The `Q` in (3) removes the ordinary half constant. These are the
already proved full six-class estimates; they are retained for the
off-diagonal and complementary blocks, rather than charged to the
negative block without distinction.

The inherited18-feature Gram bound `Gamma` is valid also on this
independent half. Every higher support lies entirely in the core or
the private pair; their cross-factor Grams vanish exactly. Within the
core, conditioning a vertex leaves at least `(p−7)/4` choices, while
the frozen proof uses the smaller `(p−15)/4`; in the private pair,
`p−1` choices dominate the frozen `p−5`. The same within-factor
common-star estimates therefore apply, and retaining the unused
cross-factor absolute row charges only enlarges `Gamma`.

Set the following conservative finite bounds:

\[
 c\ge\|C\|,\quad
 d_a=da/a_{\rm minus},\quad
 E_{0P}=2r\,da(\sqrt{30\Gamma}+2)+2a_2N.               \tag{4}
\]

For `c` use the inherited rectangular domain-gap cap, whose normalized
endpoint majorant is already proved. The coarser
`sqrt30 Gamma r+N` is also valid but unnecessary. In particular the exact
old negative price on `P_-` is `a2 c`, without a leading-star triangle
error.

To justify the last bound, compare only the two old rank/centered
terms with their leading stars. The `T[C,C]` term has zero `P-P`
compression exactly; its former `k²q+2krN+N²` price is unnecessary
on that block. The retained positive `aa*⊗J` vanishes on `P_-`.

The rank/rank linear term differs from the unweighted leading pair
matrix by at most

\[
 E_{m rank}=r(2\delta+\delta^2).
\]

Its remaining core centered/centered `P1` block has norm at most
`(2/3)r c²`; the private `P0` block is positive and may be retained.
The centered pair Gram is at most the identity, so no extra frame
factor is required for this `r c²` bound. Let `alpha,b0,b,gamma` be
the residual-gap bounds, with

\[
 b_0=\rho M(2a_2+c)/3,\qquad
 M=16\sqrt{a_+},\quad \rho=q[4/(1-q)+2q].
\]

Take `s_+=1+t²+2tqr`, `s_-=1+t²(1−4q)`, so `s_-≤s≤s_+`.
Let `g(lambda)` be the root above `sqrt26` of
`3g³+lambda g²−90g−26lambda=0`. For `0≤lambda≤15`, the other
negative blocks are bounded by `max(2,lambda/3)≤5<g(lambda)`.
Choose a rational `0<Lambda≤15` with `k=2t/Lambda≤s_-`.
The exact decomposition

\[
 sK+2t rM_{\rm pair}
   =(s-k)K+k(K+\Lambda rM_{\rm pair})
\]

retains the sharp rectangle cap in the first summand. Only the second
summand pays the finite feature-frame and leading-remainder charges.
A negative `P_-` price is therefore

\[
 G=(s_+-k)a_2c+k\{g(\Lambda)r\Gamma+E_{0P}\}
       +2tE_{\rm rank}+{4t\over3}rc^2+t^2\alpha.        \tag{5}
\]

For the complementary linear block, (3), the fact that `R` is
ordinary-constant-orthogonal, and the exact private pair placement
give

\[
 d_L=E_L+rd_a^2/3+qrc^2\ge\|RL_0R\|.                 \tag{6}
\]

The last term accounts for subtracting the raw mean `qrK`; the core
leading pair term is killed by the private mean-zero projection.

## The two off-diagonal blocks

The angle of `P_-` to the ordinary constant is at most `d_a`. The
private part of `M_pair` has coefficient `1/3`; the core parts have
private-constant output and vanish against `R`. Splitting with `Q`
in (3) therefore gives

\[
 b_L=E_L+rd_a/3+d_a(\ell_0r+E_L)
       \ge\|RL_0P_-\|.                               \tag{7}
\]

For the positive constant block a slightly different split is useful.
Write `(a/a2)⊗1` as its ordinary constant plus its `Q` component.
The latter has norm at most `d_a`. The leading pair matrix sends
this particular `Q` component into `U⊗1`, which is killed by `R`.
Thus

\[
 h_L=\ell_0r+E_L(1+d_a)\ge\|RL_0S\|.                 \tag{8}
\]

The raw-mean subtraction does not affect (7) or (8), since `K`
reduces `S,P_-,R`. The square module supplies
`||RES||≤b0`, `||REP_-||≤b`, and `||RER||≤gamma`.
Eliminate the positive `S` block by its Schur complement. A sufficient
price on the remaining `R` block is consequently

\[
 D=s_+c^2+2td_L+t^2\gamma+
       {(2th_L+t^2b_0)^2\over s_-a_{\rm minus}^2},
 \qquad B=2tb_L+t^2b.                                 \tag{9}
\]

If `G>D`, the resulting full independent-half operator satisfies

\[
 W\succeq-\left(G+{B^2\over G-D}\right)I.             \tag{10}
\]

This is a full-space lower bound; its positive constant block has
already been eliminated. It does not need a second marginal Schur
penalty after physical compression.

## Physical transfer and unchanged marginal data

Use the old `h`, collision cap `D_old`, pair-spike mass `P_spike`,
old scalar-normalizer error `eps`, physical score bound `B_H=2+r`,
mean bound `hmean`, and square comparison error `e`. A complete
positive collision charge for the weighted soft kernel is

\[
 C_w=(1+2tB_H+t^2B_H^2)D_{m old}
        +\left({2t\over hr}+{t^2\over hq}\right)P_{m spike}.
                                                                  \tag{11}
\]

The old physical tilt normalizer remains at least
`z=1+t²−2t hmean−t²e`. Thus the full fixed-half negative coefficient is

\[
 g_{m new}={h^{-1}[G+B^2/(G-D)]+C_w\over(1-\varepsilon)zr}.
                                                                  \tag{12}
\]

The already proved marginal variance, range multiplier, centered norm,
and positive coefficient may all be retained unchanged. The law has
not changed. In particular (12) alone never licenses reuse of old
untilted marginal data.

For a uniform endpoint certificate, compute positive majorants for
`G/r,D/r,B/r` at `p0`, say `G0,D0,B0`. After checking `G0>D0`, use
`G0+B0²/(G0−D0)` as the common soft coefficient for every `p≥p0`.
This avoids inferring monotonicity from an interval denominator with
opposing terms. Every constituent normalized majorant in (4)--(9)
is positive increasing in `q,r`, with decreasing positive lower
denominators. The chosen rational `Lambda` stays fixed above the
endpoint, and `k≤s_-(p0)≤s(p)` keeps both summands nonnegative.
The physical transfer in (11)--(12) then has the same
uniform direction as the inherited collision and normalizer inputs.

The local-law worker independently reviewed the assembled three-block
argument, ordinary-constant angles, physical transfer and reuse of the
same-law marginal data on 2026-10-25. The arithmetic runner rebuilds
the inherited primitives in an explicitly selected historical layout;
it creates no checkout aliases and modifies no frozen provider.
The same reviewer separately checked the fixed-`Lambda` interpolation:
both coefficients are nonnegative under `2t/Lambda≤s_-`, and each
summand has its own valid `P_-` lower bound. No leading error from the
second summand is charged to the first.
