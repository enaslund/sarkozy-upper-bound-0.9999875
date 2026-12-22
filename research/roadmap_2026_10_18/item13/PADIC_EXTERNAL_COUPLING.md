# Finite p-adic external coupling with no zero residue shifts

Item13 new theorem proposal, 2026-10-18. This changes the **external
index law**, not any reference field law. Every depth is fixed before
N varies. The proof below supplies the new local coupling, conductor-depth
energy, exact fibres and accepted-square interface. The global reference,
completion, moment and density-linear comparison theorems remain the
same explicit inherited premises as in the current candidate. Numerical
integration and independent review are separate gates.

## 1. Finite external groups and physical acceptance

Let P be the finite set of primes p=3 mod4 below the fixed Q3, including
3. Choose an integer m>=2, later m=64, and set H=2m. Replace the external
modulus by

    M_ext = 8 product_(p in P) p^H.

The external index for each of the six queries consists of a uniform
interval b in Z/KZ, a uniform residue s modulo M_ext, and independent
increments as follows. Modulo 8 use +1. At p^H choose t uniformly from
Z/p^H Z subject to p^m not dividing t, and use the increment r=t^2.
All choices at different primes and queries are independent. Each local
transition is convolution with a probability distribution and is doubly
stochastic. On each side separately the query indices remain independent
and uniform. The two endpoints of a coupled query are not asserted to
be independent. Averaging each normalized fibre input still gives the
original lift.

Every realized r is nonzero modulo p^H and has valuation 2j<H. Its unit
part is a square modulo p^(H-2j). No zero residue branch is retained or
charged as an exception: it is excluded in the definition of the root
law, and its normalization is explicitly paid in the operator norm.
The difference modulo 8 remains 1. Consequently all ordered accepted
physical query pairs still satisfy actual-square cancellation, by §4.

The field/reference group is unchanged. Its primes are disjoint from
P, just as before. M_ext is a fixed finite integer, so replacing M0 by
M_ext enlarges only fixed constants in the existing input moment and
large-scale cutoff estimates. It does not alter any exponent in N.

## 2. Primitive-conductor norms, including the top depth

Write epsilon=p^(-m). The excluded roots have probability epsilon,
and their squares are 0 modulo p^H. For a primitive character of
conductor p^k, 1<=k<=H, the full uniform-root square transition has
Fourier multiplier

    G_k(a) = p^(-k) sum_(t mod p^k) exp(2 pi i a t^2/p^k), p not dividing a.

The normalized Gauss recurrence is G_k(a)=p^(-1)G_(k-2)(a) for k>=2,
with G_0=1 and |G_1|=p^(-1/2). To prove the recurrence, write
`t=u+p^(k-1)v`, sum first over v mod p, and note that this sum vanishes
unless p divides u; then substitute u=pu'. Therefore |G_k|=p^(-k/2).
At the even top depth H=2m, G_H=p^(-m)=epsilon for every primitive a.

After excluding the zero-square roots, the exact multiplier is

    lambda_k(a) = (G_k(a)-epsilon)/(1-epsilon).             (2.1)

In particular lambda_H=0 exactly. For k<H define the sufficient tails

    delta_k=(p^(-k/2)+epsilon)/(1-epsilon),
    delta_0=1, delta_H=0.                                 (2.2)

For p>=3,m>=2, delta_1<1: it suffices that
`p^(-1/2)+2p^(-m)<1`, whose largest left side occurs at p=3,m=2
and is below 1 (squaring 7/9>1/sqrt(3) verifies it). The sequence in
(2.2) is nonnegative and decreasing. It dominates |lambda_k(a)| for
all primitive characters; at k=H the exact norm is zero. Thus the
random depth J in {0,...,H-1} with

    Pr(J=j)=delta_j-delta_(j+1)

is an actual probability law. Its tails are Pr(J>=k)=delta_k, including
the exact top tail Pr(J>=H)=0. No independent-coordinate model for the
digits is asserted.

## 3. The nested conditional-energy identity and its moment

On Z/p^H Z let E_j average a function conditional on its residue modulo
p^j, with E_0 the full average. For the character exp(2 pi i a s/p^H),
E_j retains it exactly when p^(H-j) divides a, equivalently when its
reduced conductor divides p^j. Hence E_j is the orthogonal projection
onto conductors <=p^j; P_k=E_k-E_(k-1), k>=1, and P_0=E_0 form an
orthogonal decomposition. Convolution preserves each P_k.

For a Hilbert-valued function X, orthogonality gives exactly

    E_J ||E_J X||^2
      = ||P_0 X||^2 + sum_(k=1)^H Pr(J>=k)||P_k X||^2.     (3.1)

The same identity holds in any positive reserved Gram seminorm after
factoring out its null space. Across different primes and queries,
independence of the depth variables makes the inclusion coefficient on
an exact conductor vector equal to the product of its delta_k values.
The product convolution norm is at most that product. Cauchy--Schwarz
therefore gives precisely the original coupling and centered signed
joint-Gram inequalities, now using independent **depths** rather than
Bernoulli inclusion of full primes. All field Gram maps commute with
these external-index projections. Interval and modulus-8 coordinates
still have norm and selection probability 1.

The actual conditional expectation of the input is also exact. Uniform
s modulo p^H conditioned on s mod p^j satisfies

    E[p^H 1_(n=s mod p^H) | s mod p^j]
          = p^j 1_(n=s mod p^j).

CRT and independence across queries give the same product of normalized
fibre inputs as before, with D0=8 product p^J. There is no use of
independent p-adic digits under a correlated field reference.

The least-square comparison step is

    R_min(D0)=16 product p^(2 ceil(J/2)).

Let w=2c and z=p^(2w)=p^(4c). Summation by parts in the finite depth law
has jumps only at the odd depths, and gives the exact selected moment

    L_p = E z^(ceil(J/2))
        = 1+(z-1) sum_(l=1)^m z^(l-1) delta_(2l-1)
        = 1 + { (z-1)p^(-1/2) [1-(z/p)^m]/[1-z/p]
                    + epsilon(z^m-1) }/(1-epsilon).      (3.2)

The formula remains correct though the maximal possible depth is 2m-1:
ceil((2m-1)/2)=m. The top tail delta_H=0 introduces no missing jump.
For 0<4c<1, z<p and all denominators in (3.2) are positive.

The full one-query moment is

    M=(16K)^(2c) product_(p in P) L_p.                    (3.3)

Prime 3 is included in the product and is **not** still hidden in a
fixed factor 144. The six-query factor is M^6, by the same independent
query depths and the unchanged complementary-slot occurrence identity.
Keep all depths fixed through those complementary folds, combine their
square-root estimates, and only then average; each query still occupies
exactly two physical slots. No higher conductor moment is introduced.

For numerical work define

    L_p,infinity = 1+sqrt(p)(p^(4c)-1)/(p-p^(4c)).          (3.4)

This is a comparison expression, not an infinite-depth construction.
For every p>=3 and p<Q3, put e=3^(-m), Z=Q3^(4c). From (3.2),

    L_p <= L_p,infinity * [1+e Z^m/(1-e)].                (3.5)

Indeed first discard the negative geometric tail; the remaining error
relative to L_p,infinity is at most epsilon z^m/(1-epsilon).
For n=|P| the whole product's extra logarithmic cost is at most
`n e Z^m/(1-e)`, using log(1+x)<=x. At m=64 this is explicitly computed
outward and is tiny; it is never replaced by zero. Equations (3.2)--(3.5)
keep the construction finite and quantify its exact truncation cost.

The infinite comparison factor is decreasing in p when 0<4c<1/2.
Set theta=4c, t=(log x)/2. Its nonconstant part is exactly
`sinh(theta t)/sinh((1-theta)t)`. Its logarithmic derivative is
`theta coth(theta t)-(1-theta)coth((1-theta)t)<0`, because
`u coth u` is increasing for u>0: its derivative has numerator
`sinh u cosh u-u>0`, whose derivative is 2sinh^2 u. Thus the existing
count bins remain available as a simple outward fallback. The more
accurate finite Taylor pricing uses exact prime counts/S1/S2 as before.

## 4. Cancellation at the new nonunit external residues

There are two equivalent routes. The direct local root-lifting argument
is short. If p^H divides the pinned modulus and the accepted difference
has valuation 2j<H, choose one root a modulo p^(H-j) with v_p(a)=j and
`a^2=r mod p^H`. Its lifts are `a+p^(H-j)t`. For every s>=1, the map

    t -> [(a+p^(H-j)t)^2-r]/p^H mod p^s

has unit derivative modulo p: its linear term is `2(a/p^j)t`, while
the quadratic coefficient is divisible by p because H-2j>=1. Hensel
lifting makes it a bijection modulo p^s. Thus squares of the chosen
root lifts are uniform over every higher lift of r modulo p^H.
Every primitive additive character above conductor p^H averages to
zero; lower conductors give the fixed phase. The normalized indicator
of this root class has period p^(H-j)<=p^H, mean one and Fourier l1
norm at most p^H. CRT with all other pinned factors and the unchanged
odd-root modulo-8 condition gives exactly the same retained coefficient
rule and the same sufficient bounds by the full pinned modulus D as in
the unit actual-square kernel. The new H and prime set are fixed.

Alternatively apply item06 PRIME_POWER_INTERFACE.md §6 verbatim,
including the new external primes among the divided fixed factors.
Let R be the product of p^(2j) for every nonunit pinned factor, and
D'=D/R. Then R is an odd square, rad(D')=rad(D), and every divided
prime retains positive exponent H-2j (in fact >=2 here). The common
residue change n=t+Rn' preserves ordering and square avoidance. The
normalized Fourier pairing transforms with its full factor

    D sum g(xi) Fhat_N(-xi) Jhat_N(xi)
      = R(N'/N)^2 D' sum g(eta) Fhat'_(N')(-eta) Jhat'_(N')(eta).

Every remaining outside conductor is coprime to R; multiplication by R
permutes it and preserves the unit-square multiplier. The resulting L2
bound and all fixed cutoff constants are uniform over the finite set
of possible R. Crucially no zero branch is divided and no conditioned
prime disappears from D'. This supplies the same density-linear
accepted-pair cancellation after unconditional index/residue averaging.

## 5. Comparison and restoration

A selected external depth gives precisely the integer fibre modulo
D0 above. Together with any selected reference atoms its full pinned
modulus is D=D0 D_E, with coprime factors. Use R_min(D). The exact
coefficient normalization and the density-linear Jensen estimate are
those in EXACT_CLASS3_AND_MINIMAL_STEP.md §3. Every outside affine map
is a square unit because R_min(D) is a square and its prime support
lies among the pinned primes. This includes the existing class-one
prime-power reference factors without changing their law.

The selected reference atoms are restored by common translations of
the full correlated law and its seminorm triangle inequality. External
p-adic depths are only index conditioning, not new reference atoms.
All external normalized input suprema are bounded by the fixed M_ext,
and their unconditional original L2 density is retained as in item05
and item06's finite-density moment interface. Thus the new construction
has the same N exponents and the same theta=1 induction gates.

## 6. Scope

This is a genuine escape from the one-step nonzero-square **field**
kernel optimum: it changes the external groups and the admissible
nonzero square residues. It does not contradict that Frobenius theorem.
No odd-skew cancellation, all-cut positivity of lambda, independent
conditional field labels, or infinite-depth limit is used. Quantitative
pricing must use finite m and the changed base 16 in (3.3). The complete
integrated theorem and record gate remain required even if its scalar
closing contracts.
