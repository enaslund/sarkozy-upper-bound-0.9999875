# Finite two-adic extension of the external coupling

This supplements PADIC_EXTERNAL_COUPLING.md. It changes only the external
2-primary index, replacing the deterministic shift modulo8. The odd
prime construction and the reference field remain unchanged. All
statements are finite; take m=64 after the proof. This proposal still
requires an independent proof and source-adapter review before promotion.

## 1. Accepted increments and exact conditional multipliers

Let m>=3, H=2m+1, and let t be uniform modulo2^H conditioned on
2^m not dividing t. Use r=t^2 as the increment on Z/2^H Z. Every
retained r has valuation2j with j<=m-1, so H-2j>=3, and its unit part
is1 modulo8. In particular r is nonzero modulo2^H. The local transition
is convolution, hence doubly stochastic. Each half separately has the
same independent uniform query indices as before.

Put epsilon=2^(-m). The excluded roots have probability epsilon. For a
primitive character of conductor2^k, the Fourier average of their
squares is1 when k<H, since every square is divisible by2^(H-1).
At k=H their squares are0 and2^(H-1) with equal probabilities, so this
average is0. Thus, writing G_k for the full uniform-root Gauss average,

    lambda_k=(G_k-epsilon)/(1-epsilon)  (1<=k<H),
    lambda_H=G_H/(1-epsilon).

For odd a, G_1(a)=0, while |G_k(a)|=2^(-(k-1)/2) for k>=2.
An elementary proof is obtained by squaring the modulus of the Gauss
sum. Write the two root variables as x and x+h. The inner sum over x
vanishes unless2^k divides2h, so only h=0 and h=2^(k-1) survive. For
k>=2, both surviving phases are1, and the squared unnormalized modulus
is2^(k+1). At k=1 the two terms cancel directly. This proves the norm
formula without choosing a Gauss phase.

The following decreasing tails dominate every exact conductor norm:

    delta_0=1,
    delta_1=delta_2=(1/sqrt(2)+epsilon)/(1-epsilon),
    delta_k=(2^(-(k-1)/2)+epsilon)/(1-epsilon) (3<=k<H),
    delta_H=epsilon/(1-epsilon), delta_(H+1)=0.

The first tail is below1 because m>=3 and1/sqrt(2)+1/4<1.
All masses delta_j-delta_(j+1), 0<=j<=H, are nonnegative. The top
tail is not discarded: the largest selected depth can be H.

The nested projection identity in PADIC_EXTERNAL_COUPLING.md §3 applies
unchanged at2, including this top depth. The Fourier multiplier at k1
is small, but it is correctly dominated by the larger k2 tail because
conditioning on residue modulo4 necessarily also retains parity.

## 2. Exact finite cost and explicit comparison majorant

Set z=2^(4c), with0<4c<1. Since the least square multiple of2^J is
2^(2 ceil(J/2)), the moment is determined by odd tails:

    L_2,m=1+(z-1) sum_(l=1)^(m+1) z^(l-1) delta_(2l-1)
      =1+{(z-1)[1/sqrt(2)+z/(2-z)(1-(z/2)^(m-1))]
                    +epsilon(z^(m+1)-1)}/(1-epsilon).

The last term in the odd-tail sum comes from the exact top tail
delta_H=epsilon/(1-epsilon), where ceil(H/2)=m+1. Its cost is included.

Define the comparison expression

    L_2,infinity=1+(z-1)[1/sqrt(2)+z/(2-z)].

Discarding the negative geometric truncation and using L_2,infinity>=1
gives the finite, explicit inequality

    L_2,m <= L_2,infinity[1+epsilon z^(m+1)/(1-epsilon)].

Thus the finite-depth logarithmic surcharge is at most
epsilon z^(m+1)/(1-epsilon). It is computed outward, not set to zero.
With both odd and2-primary changes, the fixed base is now K alone:

    M=K^(2c) L_2,m product_(p=3 mod4,p<Q3) L_p,m.

The factors16 and144 do not remain anywhere in this moment.

## 3. Actual-square cancellation at every retained two-adic residue

Suppose the full pinned kernel modulus has2-part2^H, and the accepted
difference r has valuation2j with H-2j>=3. Choose a root a of r modulo
2^H with valuationj. Pin the integer root to the class

    a modulo2^(H-j-1).

This class preserves its square modulo2^H. Moreover

 [(a+2^(H-j-1)t)^2-r]/2^H
      =constant+(a/2^j)t+2^(H-2j-2)t^2.

The linear coefficient is odd and the quadratic coefficient is even.
Consequently the derivative is odd, and this polynomial induces a
bijection modulo2^s for every s>=1, proved by lifting one binary digit
at a time. Squares of the pinned root class are uniform over every
higher lift of r modulo2^H. Primitive characters above conductor2^H
average to zero, while all lower conductors give the fixed phase.

The normalized root-class indicator has mean1, period2^(H-j-1)<=2^H,
and Fourier l1 norm at most2^H. CRT with the odd root classes gives a
normalized periodic root weight whose period, supremum and Fourier l1
norm are all at most the full pinned modulus D. Therefore every major
arc, minor arc, cutoff and L2 estimate in paper/sections/06_kernel.tex
uses the same bounds by D as before. The set of outside frequencies
continues to be coprime to D, so it contains only odd denominators and
the existing unit quadratic multiplier is unchanged there.

This verifies the complete local-factor replacement in that proof.
Its hypotheses change from a strict unit square modulo8 to the stated
finite nonzero even-valuation square class; its conclusion, D
normalization and square-difference-free annihilation remain identical.
The root weight is still supported on positive integer squares and
the interval ordering condition is unchanged.

## 4. Comparison and size gates

Conditioning an external index on its residue modulo2^J gives exactly
the normalized fibre2^J1_(n=s mod2^J), even for J=0 or J=H. With odd
selected depths and selected reference atoms, use the least square
multiple of their full modulus. Its coefficient cancellation, density
linearity and common-translation restoration are unchanged. The2-part
is now selected rather than fixed, so the physical accepted-pair
kernel modulus still contains2^H while a comparison fibre can have
2-part1. These are different roles and no inverse of an even number
is taken modulo a pinned2-primary field atom: there is no such atom.

All added prime powers are fixed before N varies. They enlarge fixed
cutoffs and input suprema only, and the existing finite-density input
moment estimates retain the original powers of N. In particular,
the full physical pinned modulus must still be included in the
actual-square cutoff, even when selected comparison depths are small.

This is an extension of the new odd-prime construction, not a change
to any reference-field price, direct mean, or matching edge polynomial.
