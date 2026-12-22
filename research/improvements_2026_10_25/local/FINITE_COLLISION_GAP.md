# A finite collision gap for the unchanged L20 root

This is a proposed finite improvement for the **unchanged** physical
accepting root and its fixed uniform induced half chart. It uses the
proved exact projections in COLLISION_ACTIVE_PROJECTIONS.md. The old
marginal variance, positive coefficient, range and layer prices can be
retained because the law is unchanged. Independent review is required
before selecting the new negative coefficient.

Put q=1/p, r=sqrt(q), theta=(1-q)(1-3q)(1-7q), and
h_-=(1-4q)(1-5q). Work first on independent uniform K22 core and
ordered distinct private pair. Write A=a tensor1+C, a2=||a||2,
c=||C||. The exact swapped rectangle K=T[A,A] reduces

    S=span{(a/a2) tensor1}, P_-=P minus S, R=I-P,

and its three diagonal lower bounds are a2², -a2 c, and -c².
All retained bounds on a2,c/r,||Z||² and the old scalar normalizer
are the authenticated rectangular-domain-gap bounds. They are not
recomputed by a new extraction rule here.

## 1. The remaining polynomial on a single pin

For a core pin C_i=D_j=t, remove the four incident edge factors.
They are the two half multipliers f_{sigma_j}(b;t) and
f_{sigma_i}(b';t), each bounded by4. The remaining kernel is a
swapped product of two three-core/two-private rectangles A_i,A_j.
Given one fixed core coordinate, the other three have density
16/theta relative to the three-label cube. The private pair has
density1/(1-q). The six-edge K32 expansion has17 nonempty stars
and46 other masks. Each star has full-cube operator norm at most r.
Every other mask has a two-matching, inducing a matching, path, or
K22; its norm is at most2q with the selected output and input
distinctness retained. Fixing the third output coordinate adds only
one-variable input multipliers and separate output exclusions.
Congruence therefore gives

    ||A_i-J|| <= d_c := 4(17r+92q)/sqrt(theta(1-q)).        (1)

The fixed-core conditioning does not couple input and output labels.
The same bound holds for either core role and every fixed t.

We use the following stronger version of(1). On the full independent
cube, group the17 stars before taking their norm. Every raw star
map has norm at most r: its Gram is a Schur product of Paley Grams,
whose diagonal is at most1 and norm at mostq. Distinct output
supports are exactly orthogonal ANOVA spaces. On nonzero additive
translation sectors, the three singleton and four higher output
supports, and the two singleton plus one pair input supports, give
a7-by3 coefficient matrix. Collapsing its two identical singleton
columns gives the two-column Gram

    [[14, +/- i sqrt2], [-/+ i sqrt2, 3]].

The retained core signs sum to+1 or-1. Its top eigenvalue is
(17+sqrt129)/2<16. On zero translation frequency the only blocks
are2 sum_(|S|>=2) sigma_S m_S tensor1, whose four orthogonal
output supports give norm at most4r, and3·1 tensor m_pair, whose
norm is at most3r. Their input and output spaces are orthogonal.
Thus the full star sum, INCLUDING its auxiliary constant modes,
has norm at most4r. The strengthened bound used below is

    ||A_i-J|| <= d_c :=4(4r+92q)/sqrt(theta(1-q)).         (1a)

For a private pin b_l=b'_m=t, its incident half multipliers are
K_C(t),K_D(t), each bounded by16. The remaining rectangle is K_C(s)
with s uniform outside t. Its fifteen nonconstant masks are stars,
so

    ||A_private-J|| <= d_p :=4sqrt15 r/sqrt(theta(1-q)).    (2)

Here the fifteen output supports are exactly orthogonal ANOVA
spaces on the full four-label cube. Each raw star is a contraction
after division by r, so their sum has norm at most sqrt15 r before
the displayed actual-output/input congruence. The weaker15r triangle
would also be valid but is not used.

These are full operator bounds, including constants. In particular
the remainder of a swapped product is at most2d+d². A single
equality has the exact conditional disintegration q E_t on its
uniform coordinate. Cauchy--Schwarz over t recovers the original
half norms. If B is the sum of the twenty constant pin-incidence
kernels from the preceding note, and D_sum is the sum of the actual
twenty single-equality kernels, then

    ||D_sum-B|| <= E_pin
       :=256q(2d_c+d_c²)+1024q(2d_p+d_p²).                (3)

The coefficients are16 pins times4² and4 pins times16².
Thus E_pin=8192(1+sqrt15) qr+O(q²). No injectivity mask between a free
input and a free output has been dropped inside a character norm.

## 2. Multiple pins and physical conditioning

The sixteen core/private cross equalities vanish pointwise because
K_C(t)=0 at every core label. The remaining twenty equalities are
the sixteen core/core and four private/private pairs. On two
six-distinct halves, two compatible equalities form a matching;
shared-endpoint equalities are impossible. For any two input
coordinates their ordered marginal has point mass at most
2q²/(1-q): a directed core pair attains this bound, a same-side or
private pair has mass q²/(1-q), and a core/private pair has massq².
The full soft root density is at most256²=65536. Since
m-1<=binom(m,2), the positive difference between the sum of the
single-equality kernels and their union has row/column norm at most

    E_mult := 190*65536*2q²/(1-q).                        (4)

Here190=binom(20,2) deliberately includes incompatible pairs.
Equation(4) is evaluated before conditioning the input half; the
single factor1/h_- below pays that conditioning. It also covers
every higher coincidence stratum. This is a positive union bound,
not an operator-order inference from entrywise positivity.

## 3. A finite norm bound and protected compression of B

Let eta be a pointwise bound |kappa-1|<=eta, let d_a bound
||a-1||2, and let a_- be a positive lower bound for a. Put
z2>=||Z||² and angle=d_a/a_-.
The exact private-pair identity

    E_b f_epsilon(b;t)² =4(1-2q)

gives ||F_i^epsilon||²=4(1-2q). Also
||G_l||²=16 E kappa<=16(1+eta). Hence the complete full-label
pin sum obeys

    ||B|| <= b_B :=64q(2+eta).                            (5)

For its P_- compression use the exact blocks of the preceding
note. The coordinate norms satisfy
||w||,||v||,||e||<=1, ||u||<=1/sqrt(1-q), k<=1 and k'<=1+eta.
A sufficient bound is

    A0=4q+60q²z2,
    A1=2q(1+eta)²+16q²,
    X=8qr[sqrt(2/(1-q))+1]
                  +2sqrt30 qr(1+eta)sqrt(z2),
    alpha=max(A0,A1)+X
                  +16q angle²+4q(eta+angle)².             (6)

Indeed the nonconstant auxiliary block uses A0,A1,X. The full-label
core constant contributes16q(1-q)²J, whose compression to the
core subspace orthogonal to a costs at most16q angle². The private
constant contributes4q kappa tensor kappa, and
||Q_a kappa||<=eta+angle. Thus no constant-label component is lost.

Assume a_-²>b_B. Eliminating the positive S block costs at most

    E_S=b_B²/(a_-²-b_B)                                  (7)

times the identity on P_- plus R. This uses the exact old reducing
spaces and the bound (5) for all new off-diagonal blocks. Next put

    G=a2 c+alpha,   D=c²+b_B,   Bcross=b_B.

If G>D, the two-block Schur bound yields

    K-B >= -[E_S+G+Bcross²/(G-D)] I.                     (8)

The Schur elimination is done once on each of these two separated
blocks; no constant-to-centered correction is silently discarded.

## 4. The finite root price and uniform endpoints

Let epsilon_Z be the retained upper error in the old physical root
mass, so its mass is at least1-epsilon_Z. Combining(3),(4),(8),
compressing to the six-distinct half, and using its mass at least h_-
gives the full fixed-half lower bound

    T_old >= -g_collision(p) r I,
    g_collision = [E_S+G+Bcross²/(G-D)+E_pin+E_mult]
                          /[h_-(1-epsilon_Z)r].           (9)

It concerns the same operator as the old balanced96q bound.
The old positive_B and all other law data may therefore be retained.

The executable uses exact rational endpoint majorants. It binds an
authenticated earlier grid row X<=p, obtaining uniform upper bounds
for a2,c/r,z2,epsilon_Z and positive_B for all primes at least X.
It computes eta=11r+2q,

    dk=sqrt((5q+34qr+11q³)/theta)+2q,
    d_a=[(2+eta+16q)dk+15q]/(1-q),
    a_-=(1-eta)(1-eta-16q),

as in the retained rectangle proof. These are used only on their
positive gates. After canceling the leading r, every numerator in
(1)--(7) is positive increasing in q,r, and every lower denominator
is positive decreasing. For (8), first replace G/r,D/r,Bcross/r by
their endpoint upper bounds G0,D0,B0. The matrix lower bound with
those fixed entries is valid at every larger prime. Check G0>D0
and use G0+B0²/(G0-D0); no monotonicity in the original moving gap
is assumed. The same direction holds for (3),(4),(7),(9).

The standalone checker re-enumerates all K32 masks and collision
matchings, checks the private-weight and conditional core counts,
and reconstructs the rational endpoint assembly independently.
Neither finite numerical eigenvalues nor Monte Carlo data enter(9).

## Independent review

The envelope and upper-law workers independently reviewed the full
pin disintegration, conditional densities, remaining polynomial
bounds, multiple-intersection price, auxiliary constants and both
Schur eliminations. Both approved the uniform proof. The upper-law
worker also independently derived the strengthened full-cube star
matrix and its zero-frequency blocks. The separate finite checker
reconstructs all masks, conditional counts and rational assembly;
its result is not substituted for the operator proof.
