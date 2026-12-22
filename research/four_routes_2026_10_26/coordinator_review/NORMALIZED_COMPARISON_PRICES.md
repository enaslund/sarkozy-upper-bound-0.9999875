# Retaining the middle reference normalization in comparison prices

Status: independent proof review passed; final full scalar reconstruction
is pending. The first refinement below changes no physical law or
first-stage price. The final subsection consistently reduces every
relevant first-stage assigned price as well.

In a piece X<=b<Y, the unnormalized middle reference has mass

    Z(b)=1+(3wD+2wS+vL)r+(6wR+3vD+2vS)r²
           +(2wC+6vR)r³+2vC r4,   r=b^(-1/2).

All coefficients are positive. A rational lower bound r_-<=Y^(-1/2)
therefore gives Z(b)>=Z_-=Z(r_-)>1. Let c be1/Z_- rounded UP to10^-30.
Then1/Z(b)<=c<1 on the entire piece. Every CP4 record change and all its
norm/arm coefficients have the common physical factor1/Z(b). The old
assigned upper prices drop that factor. Multiplying their per-piece
prices by c is consequently a valid, smaller simultaneous assignment.
All F/E leading, remainder and raw-arm prices must be scaled together;
this preserves the coefficientwise envelope polynomial and its complete
set of generic terms. Restoration gains themselves refer to the
unchanged reference and selected actual half laws, so they are unchanged.
Their monomials are evaluated at the new assigned upper prices.

The first-stage U0,P,D,V, invariant background and orbit-error coupon
coefficients are deliberately left unchanged. Their older upper bounds
remain valid. The proof does not scale those quantities selectively.

## Chosen matching diagonals require a separate price

The manuscript's chosen K_L,K_R and Q_E are intentionally UNNORMALIZED
positive additions, not normalized record masses. Their actual
coefficients and mean coupons are retained. In particular Q_E must
still pay its original S_E+A_E cap, despite the smaller CP4 E prices.
The evaluator therefore adds an explicit reserve

    R_Q=sum_i (1-c_i)(S_E,i+A_E,i)

at the source anchor. Repricing it by exp(2(a-a0)L), add R_Q to the
new T assembled from CP4 totals and to the exponent of the mean-error
term. This restores exactly the old Q_E price. The old direct F matching
price and its matching_increment are not reduced. The mean coefficients
q_i and chosen sides stay unchanged. Generic OTHER matching envelopes
are actual normalized norm envelopes and may use their smaller prices.

An initial in-progress implementation omitted this chosen-Q reserve.
Independent review identified the issue before any result was promoted;
that process was terminated and no certificate from it is used. The
corrected adapter exposes the reserve explicitly in its output and
recomputes T, J, the mean error, M and the closing number.

The final candidate requires an independent full scalar reconstruction,
including the separate Q_E cap. Merely scaling the headline S,A values
or retaining a smaller T with the old chosen mean credit is invalid.

## Consistent first-stage normalization

The same factor may also be retained in ALL first-stage assigned prices.
The physical E_add,G,H,F_fold,E_fold and E_new records all have the
reference normalization1/Z(b). For each of U0,P,D,V, let t_i be its
certified per-piece exact upper charge and let t_total be the stored
upper total. Retain its nonnegative rounding slack and assign

    t_new=(t_total-sum_i t_i)+sum_i c_i t_i.

The two folded-E tags have equal weights, so their equality is preserved.
Both the sharp and variation prices are scaled, and the complete tagged
series is recomputed. The old physical reflection-positive reference,
first-stage measures and Gram identities are unchanged.

The invariant background assignment MUST be scaled consistently:

    U_inv,new=sum_i c_i U_inv,i.

Here U_inv,i is the same exact E_add+H assignment used by the original
proof. This is bounded by the new U0 assignment; the generic remainder
and unused slack remain nonnegative. For the one-delta orbit coupon,
let s_i be the previous assigned per-tag symmetric folded-E price. Use

    delta_s,new=D_new/2-sum_i c_i s_i.

It is nonnegative on the actual33-piece source and is the difference
of two CONSISTENTLY assigned majorants in the complete polynomial.
It is not an inferred lower bound for an actual sharp norm. Every
coefficient of the full tagged/envelope comparison remains priced by
the same construction; no smaller generic series is paired with an
old, larger subtracted coupon.

Recompute R_err,B,L0, every variance restoration and mean-error term
using the new first-stage bounds. The physical lower primitives h,M,
chi,H,vD,starts and the chosen K/Q mean coefficients stay unchanged.
The separate chosen-Q reserve above remains mandatory. This extension
is implemented only under the explicit --first-normalization flag and
requires its own independent full reconstruction.
