# Restoration after an average-square root tilt

This is a finite transfer lemma. It supplies an interface for a new root
law, but is not a selected exponent input: its local numerical premises,
including the second physical cut, must be supplied separately.

Let the old symmetric probability kernel be K on the fixed probability
half space mu. Write m=K1 and assume

    sup m / inf m <= R,       ||m-1||_2 <= delta.

For three real scores H_j whose family is permuted by transposition put

    L=K times average_j H_j,
    B=K times average_j H_j^2,
    w=average_j (1+t H_j)^2,        t>=0.

Products in these displays are pointwise kernel products. Suppose the
following finite, compatible bounds hold in this same fixed half space:

    ||B-K|| <= e,
    ||Q L1||_2 <= ell,             Q=I-1 tensor 1,
    |<1,L1>| <= h,
    sup_x |E_old[average_j H_j | x]| <= c,
    |H_j| <= b on the actual accepting support.

Assume tc<1 and z=1+t^2-2th-t^2 e>0. The normalized positive tilted
law has kernel K_t=(K+2tL+t^2 B)/Z, where

    Z >= z,
    ||K_t1-1||_2 <= d_t
      := [(1+t^2)delta+2t ell+t^2 e]/z,                 (1)
    sup(K_t1)/inf(K_t1)
      <= R_t := R (1+tb)^2/(1-tc)^2.                 (2)

Indeed, Z=1+2t<1,L1>+t^2[1+<1,(B-K)1>]. Applying Q to the
unnormalized marginal proves (1); Q is an orthogonal projection, so
no extra factor two is needed for centering B-K. For (2), conditional
Jensen gives

    E_old[w|x] >= average_j (1+t E_old[H_j|x])^2
                >= (1+t E_old[average_j H_j|x])^2
                >= (1-tc)^2.

The upper bound is (1+tb)^2. The common Z cancels in the range ratio.
Positivity, accepting support and chamber symmetry are inherited from
the stated average-square construction; the inequalities do not assert
that its old marginals are preserved.

For independent prime factors i, the product marginal therefore has

    M <= product_i R_t,i,
    chi^2 <= product_i (1+d_t,i^2)-1.                  (3)

The second identity is the exact tensorization of a probability
density's second moment. These are precisely the range-ratio and
variance inputs used by the existing quadratic restoration inequality.
Thus a large, but finite, range price does not prevent use of a sharper
independently proved L2 price. Neither price may be copied unchanged
from the old root law.

For the injective quartic scores, b=2+r is the even-degree Weil bound.
A full square-kernel estimate provides e. A pointwise conditional
estimate gives the safe choice ell<=||m||_infinity c, but can be costly.
The uncentered rank/star calculation can instead retain its explicit
constant-to-feature terms to give a smaller ell. A centered operator
bound alone does not control L1 and is insufficient for this step.

The companion rational function accepts upper bounds for these premises;
it does not manufacture their local proofs or authorize their use in a
selected source. Its finite matrix replay checks the formulas, including
Jensen, normalization and product variance, on an independently specified
positive example with changing marginals.

The envelope worker independently reviewed (1)--(4), including the
centering contraction and tensor variance identity. That review corrected
the symmetry hypothesis above: the two crossed core-pair scores are
transposes of one another; their averages are symmetric, although the
individual scores need not be.

## Full-space spectral caps from the same marginal estimate

Let T be any self-adjoint mass-one kernel in a fixed probability chart.
Suppose ||QT1||<=d, ||QTQ||<=c<1, and QTQ>=-g Q, with g>=0.
The two-by-two Rayleigh comparisons give

    lambda_max(T) <= 1+d^2/(1-c),
    lambda_min(T) >= -g-d^2/(1+g).                      (4)

For the upper comparison use the matrix [[1,d],[d,c]] and
sqrt((1-c)^2+4d^2)<=1-c+2d^2/(1-c). For the lower comparison use
[[1,-d],[-d,-g]] and the same square-root inequality with 1+g.
These are comparisons of quadratic forms on the constant and centered
subspaces; no eigenvector alignment is assumed.

Thus a centered finite negative cap g=O(r), centered norm c=O(r),
and the proved marginal estimate d=O(r) give a full-space negative
cap g+O(q) and positive cap 1+O(q). These are suitable inputs to the
existing tensor extension. A pointwise marginal range 1+O(r) alone
would give a much more expensive positive product cap.
