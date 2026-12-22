# Finite triangle frames and raw-star products for the 39-trace law

This is an operator lemma, with explicit constants, for the finite layer
calculation. It does not certify the assembled root or a new exponent.
Let p be 3 modulo 4, q=1/p, r=sqrt(q), and p>=2^32. All spaces carry
probability measure. Let mu be the uniform directed cyclic triangle,
and let nu be the product of two such triangles conditioned on all six
labels being distinct. Put d=8/(1-q^2) and h=Pr(six distinct)>=1-9q.
The established triangle count gives d as the density of mu relative
to the three-label cube, and exactly (p+1)/4 completions of a fixed
oriented pair.

## 1. The 27-arm actual frame and the invariant mean frame

Use the six coordinate maps V_i and the distinct higher-star maps
W_S/r on mean-zero auxiliary labels. The 39-trace layer dictionary has
27 active arms; every higher support has size at most four. Given the
other five labels under nu, a vertex has at least (p-11)/4 available
values. Its conditional density is therefore at most

    D=4/(1-11q).

The exact actual-star diagonal identity bounds every arm's diagonal
Gram by one. The actual-star cross-Gram formula gives, for two distinct
higher supports of sizes at most four,

    ||W_S*W_T||/q <= [(5+sqrt(D-1))r+12q]/(1-q) <= 7r.

Here the symmetric-difference character sum has at most six roots,
the removed common roots contribute at most 3q, and the product of
the two means contributes at most 9q. The same established formula
bounds every singleton/higher entry by 6r and every distinct
singleton/singleton entry by 2r. Thus the complete actual frame obeys

    F*F <= (1+182r) I.                                      (1)

This uses the actual conditional half law, including cross-component
injectivity. No pinned-law affine invariance is assumed: affine
invariance is applied only to the full actual half.

For the invariant means of the score arms, a sharper separate bound
is useful. Within one triangle the common six-arm normalized frame
(three singleton stars and three pair stars) has Gram at most
1+5r on mean-zero auxiliary labels. Pair means are exactly -q and
singleton means are zero; the constant-input block has norm squared
3q, and its range is orthogonal to all nontrivial translation sectors.
The full raw six-arm synthesis therefore has norm at most r sqrt(1+5r).

For a fixed injective opposite triangle the six distinct singleton
and pair characters have auxiliary-label Gram at most
1+10r+5q. Indeed each off-diagonal entry is at most 2r+q by cancelling
common roots, and there are five such entries per row. Grouping the
score coefficients by their support in the first triangle, applying
the raw frame, and then this pointwise Gram proves

    Gram((m_S/r)_score) <=
      (1+5r)(1+10r+5q)/(1-9q) I <= (1+16r) I.               (2)

The selected supports meet both triangles in one or two labels.
Consequently this argument requires no triple-star moment theorem.

## 2. A normalized pair star times a raw star

On one triangle define psi_S(s,x)=product_{i in S} chi(s-x_i),
m_S=E_s psi_S, and U_S=(psi_S-m_S)/r. Let |S|=2 and let
|T| be one or two. Regard

    P_ST(x;s,t)=U_S(x;s) psi_T(t,x)

as a map H_s tensor L2_t -> L2(mu), where H is the mean-zero label
space. Define the unit vector

    e0(s,t)=(p 1_{s=t}-1)/sqrt(p-1).

There is an exact orthogonal-input decomposition

    P_ST=h_ST e0*+R_ST,   R_ST e0=0,
    h_ST=(E_s psi_S psi_T-m_S m_T)/sqrt(1-q).                (3)

The constants below hold uniformly:

    ||R_ST|| <= 10r,   ||h_ST||_infty <= 2;
    S!=T implies ||h_ST||_infty <= 3r;
    |T|=1 implies ||P_ST|| <= 13r;
    always ||P_ST|| <= 2.                                  (4)

Here are the full input-space estimates. Let
D f(s,t)=sqrt(p) 1_{s=t} f(s), and let D_H be its projection to
H tensor H. Exactly

    D_H*D_H=(1-2q)P_H+(1-q)J.

On the orthogonal complement of its range, inputs have zero row and
column sums and vanish on s=t. Centering thus drops. If S!=T, choose
two different triangle coordinates giving a matching or three-edge
path to s,t. Two Paley transforms bound the cube map by q. If S=T,
retain both coordinate distinctness and s!=t inside the restricted
K22 kernel, whose probability norm is at most 2q. Fixing all other
coordinates inserts only separate projections and bounded auxiliary
multipliers. Compression to mu costs sqrt(d), and division by r gives
an off-diagonal bound 2 sqrt(d) r <6r.

On the mean-zero diagonal range, cancellation of repeated roots gives
a raw star on S symmetric-difference T, removed common-root terms,
and the two centering terms. The empty-support constant vanishes.
Every nonempty raw star on H has norm at most r under mu, each
removed root costs q, and m_S=-q while m_T is either zero or -q.
After dividing by the singular value of D_H on H, the bound is

    (r+2q+2qr)/sqrt(1-2q) <2r.

The remaining input H tensor constants contributes at most q.
Adding these three bounds proves ||R_ST||<9r<10r.
Formula (3) proves the bounds on h: if S=T its numerator is
1-2q-q^2; otherwise it is at most 2r, or 2q+q^2, in absolute value.
The total bound 2 follows from the sharper h<=1 in the equal case
and h<=3r otherwise, together with 10r.

The same constants also cover T equal to the full three-label
triangle, as needed after taking symmetric differences in a quadratic
score. Here |m_T|<=2r. Since S!=T the off-diagonal graph is a matching
or path and costs at most 3r. The mean-zero diagonal costs at most
(r+4q+qr)/sqrt(1-2q)<2r, and the constant-input block costs at most
2r. Also |h_ST|<=(2q+2qr)/sqrt(1-q). Thus ||R_ST||<7r<10r and
||P_ST||<=13r. This extension does not need a triple-star moment:
only its pointwise three-root Weil bound is used.

## 3. Coordinate evaluation times a raw star

For a coordinate arm V_i and any two-element support T,

    || V_i(x;s) psi_T(t,x) || <= sqrt(d) r <3r.             (5)

To see this, first fix x_i. If i is outside T, the conditional
two-coordinate density is d relative to the independent cube, and
the full raw two-star map has norm at most r. If i is in T, the
fixed character is a contraction and the remaining coordinate has
conditional density 2/(1-q)<=d; its Paley norm is r. Integrate over
the uniform x_i. The input's first coordinate is in H, so evaluation
is exactly the V_i map without an additional constant component.

For a raw singleton, the same estimate applies unless its coordinate
is i; that exceptional evaluation/multiplication map has norm at most
one. In all cases the exact e0 image is

    (psi_T(x_i,x)-m_T(x))/sqrt(p-1),

which is at most 2r, and is zero for the shared singleton case.
Thus every coordinate/raw product has norm at most two. In particular
the conservative constants 100r, 4r and 2 requested by the finite
layer ledger are valid with room.

For the full-triangle raw support, fixing x_i leaves a raw two-star
map and a bounded fixed character. Its conditional density is d,
so (5) also holds. Its e0 image has size at most 2qr/sqrt(1-q),
which is smaller than 2r on this domain.

## 4. Reproduction and scope

The adjacent exact checker authenticates the 27-arm support count,
the conditional-density and rational endpoint gates, the triangle
count, the diagonal-input Gram identity and formula (3) at small
class-3 primes. The infinite-domain bounds follow from the positive
coefficient expressions above and their endpoint inequalities.
The inherited restricted K22 and actual-star lemmas remain explicit
premises. The proof does not replace the rooted linear or quadratic
operator calculation by an unrooted frame bound.
