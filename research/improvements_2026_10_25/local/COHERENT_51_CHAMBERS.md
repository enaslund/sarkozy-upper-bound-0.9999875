# A coherent positive law at every chamber cut

This note proves a new **all-chamber asymptotic theorem** for the
physical twelve-distinct-label accepting root. It gives no finite
remainder constant, layer-cut price, conditional-row price or global
exponent. The 51-term dictionary and every finite matrix assertion
below are reconstructed by check_coherent_51_chambers.py.

Put \(q=p^{-1}\), \(r=\sqrt q\), with \(p\equiv3\pmod4\).
All constants are absolute. The old root has six twin bases
\(0,\ldots,5\), two labels per base. Its directed complete twin edges
are
\[
 0\to2\to4\to0,\qquad 1\to5\to3\to1.
 \tag{1}
\]
At the first chamber, the left half is \(a,b,c=(0,1,2)\);
the right half, in the actual reflected chart, is
\(a',b',c'=(5,4,3)\).
Its independent-half reference is \(U(C)\otimes V(b)\), where
\(C=(a_0,a_1,c_0,c_1)\) is the injective directed \(K_{2,2}\) core
and \(V\) is the uniform ordered distinct pair. The exact accepting
rectangle is
\[
 A(C;b)=K_C(b_0)K_C(b_1)
 =a\otimes1+r(\sqrt{30}Zv^*+2we^*)+E,\qquad \|E\|=O(q),
 \tag{2}
\]
and \(K_{\rm soft}=T[A,A]\) is its swapped product.
In particular
\[
 \sup_C\|A(C;\cdot)\|_2^2\le256a_\infty,\quad
 \sup_b\|A(\cdot;b)\|_2^2\le256a_\infty,\quad
 a=1+O(r).
 \tag{3}
\]
The row identity and constant-column symmetry are the inherited
rectangle identities; no new root-density assumption is made.

## 1. The physical dictionary and positive law

On the first four-label core retain its four cubic supports and
its quartic support. Give a support \(S\) the sign
\((-1)^{|S\cap a|}\). Form all 25 products with the corresponding
five supports on the opposite core, divide their coefficients by five,
and average over the six physical chamber permutations
\[
 j\mapsto j,\ j+2,\ j+4,\ 1-j,\ 3-j,\ 5-j.
 \tag{4}
\]
Collect equal physical supports. This gives 75 nonzero coefficients,
each \(+1/15\) or \(-1/15\).

Keep a physical support precisely when, at **every** chamber cut,
either both half-core intersections have size at least two, or both
half-private intersections have size two. The result is a set
\(\mathcal D\) of 51 supports, still invariant under (4) and
independent interchanges of the two labels in every twin base.
Every half support has at least three labels. Every layer contains
at least two labels as well; this last support property alone is
not a layer operator theorem.

For \(D\in\mathcal D\), let its collected coefficient be \(c_D\), and set
\[
 H_D(x,y)=r^{-1}\mathbb E_s\prod_{i\in D}\chi(s-x_i),
 \qquad H=\sum_{D\in\mathcal D}c_DH_D.
 \tag{5}
\]
Here the twelve coordinates in (5) are the physical root coordinates,
independent of which cut is being analyzed. In particular
\[
 \sum_D|c_D|=17/5,\qquad
 \sigma:=\sum_Dc_D^2=17/75.
 \tag{6}
\]
Multiply the old physical mass-one root \(\Gamma_0\) by
\[
 w={1\over100}+(1+2H)^2
 \tag{7}
\]
and normalize. This is a strictly positive accepting law, invariant
under every chamber reflection, translations and square dilations.

**Theorem.** There are absolute \(C,p_0\) such that, for every
class-three prime \(p\ge p_0\), the Markov operator of (7), on its
**new actual half marginal**, satisfies at each chamber cut
\[
 T_w\succeq-\left({1351\over250}r+Cq\right)I.
 \tag{8}
\]
Thus the proved chamber coefficient is \(5.404<\sqrt{30}\).
The separate layer and finite-pricing obligations remain open.

## 2. Whole-rectangle covariance by operator Cauchy--Schwarz

Split a trace support into left core/private supports \(S_C,S_b\)
and right core/private supports \(T_C,T_b\). For two traces with
auxiliary labels \(s,t\), their product has normalization \(1/q\).
On \(s\ne t\), a raw two-auxiliary star map on a fixed side has norm
\(O(q)\) whenever its two supports are nonempty and their union
contains at least two coordinates. Different supports use a matching
or three-edge path; identical supports of size at least two use the
restricted \(K_{2,2}\) bound. All output distinctness is retained,
as in GENERAL_HALF_STAR_PRODUCTS.md.

Suppose this condition holds for the core supports on both halves.
Write the two modulated rectangles as
\[
 B_{st}=M_{f_{st}}A M_{g_{st}},\qquad
 D_{st}=M_{\tilde f_{st}}A M_{\tilde g_{st}},
\]
where \(f,\tilde f\) are the raw core products and the private
multipliers have modulus at most one. For each \(s,t\),
\(B_{st}B_{st}^*\preceq
 M_{f_{st}}AA^*M_{f_{st}}^*\).
After averaging, positive Gram Schur order and (3) give
\[
 \left\|\mathbb E_{s,t;\ s\ne t}B_{st}B_{st}^*\right\|
 \le256a_\infty\|F\|^2=O(q^2),
 \tag{9}
\]
and the same for \(D\). Operator Cauchy--Schwarz applied to
\(\mathbb E B_{st}\otimes D_{st}^*\), with the exact private swap
retained, gives \(O(q^2)\). Dividing by \(q\) proves \(O(q)\).
If both private support products satisfy the condition, use the
input Grams \(B_{st}^*B_{st},D_{st}^*D_{st}\) and the column bound
in (3). No independent copy of an auxiliary label is introduced.

The exact enumeration verifies this condition for **all \(51^2\)
ordered pairs**: 2537 use the core version and 64 use the private
version. This is a finite geometric premise, not a numerical norm test.
In contrast, the original 75-term family has sixteen self-squares
which do not pass this argument.

On \(s=t\), repeated roots cancel. For identical physical supports,
the contribution is \(K+O(q)\). Otherwise it is \(K\) multiplied by
the raw trace on their symmetric difference, plus at most twelve
pointwise hole terms of size \(q\).
The following raw-trace lemma controls these terms:
\[
 \|K\odot(W_S W_T^*)\|=O(q)
 \quad\hbox{if both half supports are nonempty}.
 \tag{10}
\]
If both supports meet the core, (10) follows from the same whole-\(A\)
argument with one auxiliary label: the two raw core star maps have
norm \(O(r)\). If both meet the private part, use input Grams.
The only other placement is pure core versus pure private. It reduces
to \(A\odot(W_CW_b^*)\), with the other rectangle unchanged.
Expand (2). The rank term costs \(O(q)\); the \(E\) term costs
\(O(q)\) because the raw star cross-kernel is a Schur multiplier of
norm at most one.

For its star terms, a normalized higher star times a raw star has
an \(O(1)\) exceptional \(e_0\) image and an \(O(r)\) remainder.
A centered coordinate evaluation times a raw star has bounded norm
and its \(e_0\) image is
\[
 {\,\psi_S(x_i)-m_S\,\over\sqrt{p-1}}=O(r).
 \tag{11}
\]
For \(S=\{i\}\) it is exactly zero. Therefore the old factor \(r\)
makes even the exceptional products \(O(q)\). Shared singleton
products either have independent coordinates, giving a Paley factor,
or reduce to the exact distinct-root pair sum \(-q\).
This proves (10).

If the symmetric difference is entirely on one half, its trace is
a bounded invariant function of size \(O(r)\), plus \(O(q)\) holes.
Its leading one-sided rank disappears after ordinary centering, and
the remaining product with \(K-J=O(r)\) costs \(O(q)\).
Consequently the full covariance has only one-sided invariant ranks
of norm \(O(r)\), in addition to
\[
 Q(K\odot H^2)Q=\sigma QKQ+O(q).
 \tag{12}
\]
All assertions in (9)--(12) retain acceptance. They are not inferred
from the unrooted variance identity.

## 3. The rooted linear term

At a fixed cut, let \(U_S=(\psi_S-m_S)/r\) on mean-zero labels,
and let \(C\) be the real symmetric coefficient matrix
\(C_{ST}=c_{S\cup T}\). Write \(M_S=m_S/r\).
The raw score has the exact decomposition
\[
 H=r\,UCU^*+r\,MCM^*.
 \tag{13}
\]
The first term lies in nontrivial translation sectors; the second
lies in the invariant sector.
The rectangle expansion proves
\[
 Q(K\odot H)Q=QHQ+O(q),\qquad \|K\odot H\|=O(r).
 \tag{14}
\]
Here are the shared-label details needed beyond the one-cut proof.
Core-only/core-only supports are covered by the higher-star product
lemma and its entangled contraction in
COHERENT_HIGHER_STAR_ONE_CUT.md, by linearity.
Every other dictionary entry is mixed on both halves and has at
least three labels on each half.

In a rank/star term, transform the old private arm first, multiply
its private character, and then apply the raw core star in the
score auxiliary label. This has norm \(O(r)\).
On the opposite half, transform the old core arm first and then
the raw private star, also \(O(r)\). Their product is \(O(q)\).
The rank/rank term is \(M_aHM_a=H+O(q)\), since \(a=1+O(r)\)
pointwise and the full raw score has norm \(O(r)\).

For star/star use the two old arms \((Z,v)\) and \((w,e)\).
A raw triple product
\[
 X(C;u)Y(b;v)\psi_{S_C}(C;s)\psi_{S_b}(b;s)
\]
always has bounded norm: apply \(X\otimes Y\) at fixed \(s\),
multiply by the characters and average \(s\).
For the cross-arm terms, the \(w,v\) endpoint has a free leaf,
because its support has at least three labels. Fix the two evaluated
coordinates and apply the remaining Paley transform; its norm is
\(O(r)\). The \(Z,e\) endpoint remains bounded. The common old
coefficient is \(r^2/r=r\), so these terms cost \(O(q)\).

For equal \((Z,v)\) arms, two private score coordinates likewise
give a free Paley transform. The only remaining case has one
private coordinate and at least two core coordinates on each half.
Decompose \(Z\) times the raw core star into a constant exceptional
\(e_0\) image plus an \(O(r)\) remainder. The exceptional image differs
from its constant by \(O(r)\) pointwise.
Every term with a remainder costs \(O(q)\).
For the double constant image, the old-label swap contracts the
two \(e_0\)'s against the private evaluations. The delta terms vanish
by \(\chi(0)=0\); the remaining probability operator is
\(qQ/(p-1)\) on the selected private label, hence \(O(q^2)\).
In particular it cannot create an order-\(r\) correction.
The equal \((w,e)\) case is the same argument with core and private
interchanged. This accounts for every star/star placement.

An \(E\)/star term factors through the input core product map,
then \(E\) fiberwise with the shared score label retained, then the
output private product map. Both product maps have bounded norm,
so its cost is \(O(\|E\|)=O(q)\).
An \(E\)/rank term has the free raw core and private star factors;
an \(E\)/\(E\) term costs \(O(\|E\|^2/r)\).
These are \(O(q)\) as well. This proves (14), including full norm.

## 4. Physical support and the changed marginal

Pass from independent halves to the actual six-distinct half with
the usual \(1+O(q)\) compression. Cross-root collisions have a
positive row/column majorant of mass \(O(q)\).
Outside complete root cancellation each \(H_D\) is uniformly
bounded by the distinct-root Weil estimate. Complete cancellation
requires matching at least three labels across the halves, because
every half support in this dictionary has size at least three.
Its row/column mass is \(O(q^3)\), while \(|H_D|\le1/r\) everywhere.
Thus both linear and quadratic weighted collision deletions cost
\(O(q)\), including their intersections. This is a positive union
estimate, not a deletion inside an oscillatory norm.

On the strict physical root \(H\) is uniformly bounded. The
multiplier (7) is bounded above and below by positive constants.
Equations (12)--(14), including the one-sided invariant ranks,
give a new half density \(g\) with
\[
 0<c\le g\le C,\qquad \|g-1\|_2=O(r).
 \tag{15}
\]
Its scalar normalization is \(1+1/100+4\sigma+O(r)=23/12+O(r)\).
The effective linear coefficient is therefore
\[
 \lambda={4\over23/12}={48\over23}.
 \tag{16}
\]
The exact positive constant completion
\[
 K_w=g\otimes g+QK_wQ-(g-1)\otimes(g-1)
 \tag{17}
\]
retains its first term under actual-marginal congruence and loses
only \(O(q)\). For each nonconstant star feature, the square-affine
weighted Gram and normalized trace give
\(\|(g^{-1/2}-1)U_S\|=O(r)\); this is the actual-marginal transport
proved in the one-cut note. The invariant mean features have
uniformly bounded rows, so the same conclusion follows directly
from (15). Thus transport changes every order-\(r\) coefficient
only by \(O(q)\).

## 5. Both translation sectors and the exact finite gates

On nontrivial translation sectors the full actual common-star
Gram is \(I+O(r)\). The limiting matrix is the inherited
63-feature old matrix plus \((48/23)C\). Only 28 supports are active.
The checker realifies this Hermitian matrix and proves by exact
rational LDL that
\[
 M_{\rm old}+{48\over23}C+{1351\over250}I\succ0.
 \tag{18}
\]
It is a 56-dimensional rational gate, not a floating eigensolve.

The invariant sector requires a separate check: the raw means in
(13) are not silently set to zero. The coefficient matrix has no
cross terms between its five core-only arms and ten mixed arms.
The checker proves
\[
 C_{\rm core}\succeq-{27\over200}I,\qquad
 C_{\rm mixed}\succeq-{1\over4}I.
 \tag{19}
\]
For core-only means, the unconditioned cube star means are
orthogonal with squared norms at most \(q\). The actual core
density is \(16/\theta\), so
\(\|M_{\rm core}\|^2\le16+O(r)\).

For mixed means condition on the core and group by the three
private supports \(b_0,b_1,b_0b_1\). Their raw-star synthesis has
Gram at most
\[
 q\left(1+{q\over1-q}+{2qr\over1-q}\right)I.
 \tag{20}
\]
Indeed the singleton diagonal Grams are \(qQ\), their cross Gram
is \(-q^2Q/(1-q)\), the pair diagonal is
\(qg_eQ+q^2J\), and each singleton/pair cross Gram has norm
\(q^2r/(1-q)\). For each fixed injective core, its distinct
support characters have label Gram \(I+O(r)\) by repeated-root
Weil. This proves \(\|M_{\rm mixed}\|^2\le1+O(r)\).
The later six-distinct-half compression costs \(1+O(q)\).

Combining (19)--(20), the invariant leading negative coefficient is
at most
\[
 {48\over23}\left(16\,{27\over200}+{1\over4}\right)
 <{51\over10}<{1351\over250}.
 \tag{21}
\]
The old centered invariant root is \(O(q)\).
Equations (18) and (21), with (17), prove (8) on the entire new
actual marginal. Physical chamber symmetry gives the same theorem
at all three chamber cuts.

## 6. Scope and remaining work

The unfiltered 75-family has a slightly better conditional model,
but its sixteen self-squares require a new noncomplete four-core
bound. The 282-family has further mixed covariance obligations.
Neither is inferred from this theorem.

Even for the proved 51-family, a layer-cut lower and positive cap,
explicit finite constants, marginal/range prices and compatible
native completion are required before changing the global exponent.
The positive floor \(1/100\) is retained for a uniform inverse
marginal bound; no claim is made that it is optimal.
