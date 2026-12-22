# The full common-star operator improves the L20 completion

This changes only the spectral estimate for the existing middle L20
root. Its physical law, six-label half reference, nonstar extraction,
collision bound, modular root-marginal variance and exact averaged-star
normalizer are retained. No historical certificate is edited.

Let p be3 modulo4, p≥2²⁴, q=1/p and r=√q. The actual cut reference
μ is uniform on injective halves

    (a₀,a₁,b₀,b₁,c₀,c₁), with a_i→c_j for all i,j.

The normalized twelve-label L20 root kernel is T on L²(μ). Its two
marginal laws agree and are the root half law ν_L. Therefore
u=T1−1 has squared normχ²(ν_L||μ), bounded by the already proved
modular root-half varianceχ_p. This is exactly the same measure pair
as in the completed continuation. In particular no additional density
transport is required for the feature estimate below: every feature
uses the actual cut reference μ.

## The exact full leading matrix

The signed cross incidence matrix is

    D=(0,0,-1,-1,0,0)
      (0,0,-1,-1,0,0)
      (1,1,0,0,-1,-1)
      (1,1,0,0,-1,-1)
      (0,0,1,1,0,0)
      (0,0,1,1,0,0).

Use all six singleton features V_i and one higher-star feature W_S/r
for each of the twelve distinct supports

    01,014,0145,015,04,045,05,14,145,15,23,45.

Here W_S f(x)=E_t∏_{j∈S}χ(t−x_j)f(t) on mean-zero label inputs.
The exact general actual-star identity gives W_S*W_S≤qI. The
centered raw star operator is r F M(P/r)F*, where F synthesizes the
eighteen features. For a left star centered at i its matrix entry is
(-1)^|S|∏_{j∈S}D_ij; for a right star it is∏_{i∈S}D_ij. The singleton
block is D(P/r). The common Paley operator satisfies(P/r)²=−I, so
the matrix acts on its two phases i and−i. The two matrices are
complex conjugates.

The18×18 matrix M(i) is Hermitian. Exact integer algebra gives

    det(λI−M(i))=λ¹⁴(λ²−4)(λ²−30).

Consequently its exact norm is√30. The executable reconstructs all
entries from D and verifies this characteristic polynomial symbolically.
It does not assume the numerical eigenvalue. Centering is essential:
the raw higher-star means contribute row/column rank-one terms, and
centering on both half spaces kills them exactly.

## A uniform actual feature bound

For any two higher supports S,T, the exact cross Gram on mean-zero
labels isαI+βP. With

    A=E_xE_t ψ_S(t,x)ψ_T(t,x),
    C=E_x m_S(x)m_T(x), B=E_x〈ψ_S,Pψ_T〉,

one hasα=q(A−C)/(1−q), β=B/(1−q), and
||αI+βP||²=α²+qβ². The trace and Hilbert–Schmidt pairing with P
prove these identities; the general frame review and exact finite
checks independently verify their signs and normalization.

Put a=|S|, b=|T|, d=|S△T| and c=|S∩T|. For S≠T let

    A_d=0 if d=1, q if d=2, (d−1)r if d≥3.

Then |A−C|≤A_d+[c+(a−1)(b−1)]q. For a pivot j∈S△T, conditioning
every other half label and using Paley orthogonality gives
|B|≤qθ_j, where θ_j² bounds the excess of its conditional maximum
density above uniform. For the K22 half, the four nonisolated labels
have at least(p−3)/4 common neighbours before excluding at most
three other fixed labels, hence

    θ_j²≤4/(1−15q)−1, j∈{0,1,4,5}.

The isolated labels have exactlyp−5 choices, so

    θ_j²≤1/(1−5q)−1, j∈{2,3}.

Choose the smallest valid pivot. The normalized higher-star cross
Gram is therefore at most

    sqrt((A_d+[c+(a−1)(b−1)]q)²+qθ_j²)/(1−q).

For a singleton i and a star S of size a, the same exactαI+βP
identity gives the following upper bounds after division by r:

    sqrt([r(1+(a−1)r)]²+(ar)²)/(1−q),       i∉S;
    q sqrt(1+q)/(1−q),                     i∈S,a=2;
    2sqrt(2)q/(1−q),                       i∈S,a=3;
    sqrt([(a−1)q]²+[(a−2)r+q]²)/(1−q),    i∈S,a≥4.

For the third line, the repeated root leaves a two-root Paley sum−q,
and deleting the repeated root adds at mostq; its Paley coefficient
is therefore at most2q. The remaining trace term is at most2q
after normalization. For distinct singleton features use
r√(1+q)/(1−q). The diagonal feature Grams are at most the identity.

Form the symmetric18×18 nonnegative matrix of these bounds and let
Γ=1+maximal row sum. The block Schur test proves||F||²≤Γ. Every
displayed majorant is positive and increasing in q,r. This actual
frame accounts for overlapping and nested star supports explicitly;
no independence or orthogonality of the physical features is assumed.

## Natural centering and the two spectral envelopes

Let R_p=N_p+D_p be the retained raw nonstar and collision bound. Let
ε_Z be the retained improved scalar-normalizer error, including the
exact averaged-star cancellation. Then

    ||Q T Q||≤C_p=(Γ√30 r+R_p)/(1−ε_Z),
    ||u||²≤χ_p.

In the constant/centered decomposition, write

    T=[[1,u*],[u,u u*+A]], A=QTQ−u u*.

Thus||A||≤C_p+χ_p. Set

    g_p=(C_p+χ_p)/r,
    B_p=pχ_p/(1−g_p r).

The denominator is positive at every checked endpoint. The rank-one
block[[1,u*],[u,u u*]] is positive, so T≥−g_p r I. The scalar Schur
test, or the two-dimensional matrix on span{1,u}, gives
T≤(1+B_p/p)I. Indeed puttingα=1+χ_p/(1−g_p r), the Schur
complement is nonnegative because

    α−g_p r−χ_p−χ_p/(α−1)
      =χ_p g_p r/(1−g_p r)≥0.

These are precisely the two inequalities needed by the unchanged
middle tensor/completion argument. Its block inflation remains
g_p exp(B_p L/(p log p)); the native source generator must recompute
the completion weights and all dependent prices with the new table.

For endpoint extension, C_p/r andχ_p/r are positive increasing
functions of r after q=r². The latter fact is already established
by the modular variance proof. The retained N,D andε_Z have the same
positive-majorant property. Moreover pχ_p=χ_p/q is increasing.
Therefore the new g and B endpoint caps apply uniformly to all larger
class-three primes. No class-one spectral input is changed.

At p₀=23726568, the fresh arithmetic gives

    g≤5.889645989099, B<20.603906534,

compared with the previous g=6.09561849. The complete table additionally
covers all retained endpoints and2⁴⁸,2⁴⁹. The executable is
`l20_full_star.py`, whose output binds its source and the retained
scalar certificate. The root worker independently reviewed the full
star matrix, sharper singleton/star cases, exact conditional pivots,
natural-centering variance charge and positive envelope formula.
