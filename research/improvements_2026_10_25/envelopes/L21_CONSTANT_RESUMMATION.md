# Retaining the constant coefficient of the layer remainder

This is a finite improvement to the **same individual average-of-three
pair-square law** as `further_2026_10_25/local/L21_GENERAL_SQUARE.md`.
It changes no accepting edge, marginal convention, parameter, or chamber
bound. It is not a new selected source or exponent by itself.

Use that note's probability-normalized triangle operators
`Phi=J+N`, `||N||≤n`, the two independent components, and
`w_t=1+2t Hbar+t² mean(H_j²)`. Write `q=1/p`, `r=√q`, and

\[
 d_\mu={8\over1-q^2},\quad M_\Phi=d_\mu(1+q)^3,
 \quad b=6+51d_\mu,
 \quad n=r\{\kappa(1+5r)+br\},
 \quad \kappa=(\sqrt3+\sqrt7)/2.
\]

The old proof spends `3969·16q` on the coefficient independent of the
score. It may instead retain the full tensor operator `N⊗N`, of norm
at most `n²`. Its restrictions to the actual six-distinct half cost
the same `h_-^{-1}`, `h_-=1−9q`, as every other norm in the old proof.
The terms containing `H` or `H²` keep their original strict selected
four-label mask and two-Paley estimate. Thus, with `B=2+r`,

\[
 C_{\rm nn,new}=\{\kappa(1+5r)+br\}^2
              +3969\cdot16(2tB+t^2B^2).                 \tag{1}
\]

Removing that mask from the constant term requires a corresponding
change to the selected collision charge. Delete the constant part of
the **whole positive root** `Phi1 Phi2`, rather than only
`J+N⊗J+J⊗N`. Among the four selected cross equalities, two are
same-base twins and two cross components. Their positive row/column
bounds from the original proof are respectively
`64 M_Phi q` and `4 d_mu²(1+q)^5 q`. These bounds already include
all intersections of the equality events. The constant coefficient
is therefore at most

\[
 C_0=128M_\Phi+8d_\mu^2(1+q)^5.
\]

For the score-containing terms nothing changes: a single selected
coincidence has `|H|≤2r`; equal unordered score pairs have `|H|≤1/r`.
Their inherited mass bounds are `4q` and `2q²`, and the nonconstant
base has absolute density at most127. Hence

\[
 C_{\rm sc,new}=C_0+127(20tr+16t^2q+2t^2).             \tag{2}
\]

Keep the old `C_cr`, `C_in`, old mass lower bound, and tilt mass lower
bound unchanged. Set `C_new=C_nn,new+C_sc,new+C_cr`, and substitute
this single quantity into all three old formulas for the negative
bound, centered bound, and marginal row bound. In particular the new
`N⊗N` row is paid by its full norm `n²/h_-`; no assumption about its
unconditioned row or pointwise entries is used. The inherited input-half
charge `C_in` still covers the unweighted `J+N⊗J+J⊗N` term, and remains
conservative. Each physical deletion is charged once at its original
stage.

The exact saving in the remainder coefficient is

\[
 C_{\rm old}-C_{\rm new}
 =3969\cdot16-\{\kappa(1+5r)+br\}^2
   +127(4+2q)-C_0.                                    \tag{3}
\]

It tends to `62476−kappa²>62471`, independently of `t`. No sign of a
deleted kernel is used to claim that saving; both constructions above
are complete upper bounds for the same term.

The companion provider restates every scalar formula and checks its
positive gates. The triangle-frame premise holds already at `2^20`;
all other combinatorial and Paley steps are valid for `p≥11`. The
provider uses `p0≥2^30` and verifies the same denominator and Schur
gates explicitly. After cancellation of `r`, every numerator is
positive increasing in `q,r`, while every lower denominator decreases.
Thus each endpoint bounds all primes `p≥p0`. This is an explicit new
provider; no frozen domain assertion is bypassed.

The layer bound must be paired with the same parameter in a separately
proved chamber bound, root-restoration data, and a fresh native
completion before it can change a selected scalar.

Independent local-law review on 2026-10-25 passed the exact decomposition,
the `128M_Phi+8d_mu²(1+q)^5` positive collision price, and reuse of the
conservative input-half and marginal charges. In particular the proof
never deletes the constant score through the signed `N⊗N` kernel.
