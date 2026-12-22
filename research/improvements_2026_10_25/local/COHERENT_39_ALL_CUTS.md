# A 39-trace coherent law compatible with every sorting reflection

This is an asymptotic physical accepting-law theorem at **all three
chamber cuts and the layer cut**. It does not supply finite remainder
constants, changed-law restoration data, native completion or a global
exponent. It uses the whole-rectangle arguments proved in
COHERENT_51_CHAMBERS.md and adds the layer proof below.

## 1. Definition and physical symmetries

Start with the exact 51-support dictionary in
check_coherent_51_chambers.py. Keep only supports containing at least
three labels in **each layer**. There are 39, with coefficients
\(c_D=\pm1/15\). Define the physical score
\[
 H={1\over r}\sum_Dc_D\,\mathbb E_s
             \prod_{i\in D}\chi(s-x_i),\qquad
 \sigma=\sum_Dc_D^2={13\over75}.
 \tag{1}
\]
The new physical law is the old mass-one, twelve-distinct-label
accepting root multiplied by
\[
 w={1\over100}+\left(1+{12\over5}H\right)^2,
 \tag{2}
\]
then normalized. It retains every accepting edge.

Its base permutations are exactly the native chamber generators
\(\theta_a(j)=2a-1-j\pmod6\), \(a=0,1,2\), acting without changing
the layer index. It also preserves the native layer involution
\((j,\ell)\mapsto(j,1-\ell)\), simultaneously at all six bases.
These generate the required physical sorting reflections.
Independent flips at individual twin bases are not required by that
interface and are not asserted for this law.
The exact checker tests these permutations on the collected signed
dictionary. In particular this is not a one-cut law re-used at a
different cut.

**Theorem.** For absolute \(C,p_0\), every class-three prime
\(p\ge p_0\) gives self-adjoint Markov operators of (2), on their
respective **new actual marginals**, with
\[
 T_{\rm chamber}\succeq-
       \left({5413\over1000}r+Cq\right)I,\qquad
 T_{\rm layer}\succeq-
       \left({219\over100}r+Cq\right)I.
 \tag{3}
\]
The chamber statement holds at all three cuts. The two actual
marginals in (3) need not be the old induced-half measures.

## 2. Chamber proof and exact gates

Every retained chamber support still satisfies the hypotheses of
COHERENT_51_CHAMBERS.md. The exact enumeration now has 1493 core-output
Gram cases and 28 private-input Gram cases, all \(39^2=1521\) products.
The same raw-trace diagonal lemma and linear free-leaf/entangled
contraction therefore prove
\[
 Q(K\odot H^2)Q=\sigma QKQ+O(q),\qquad
 Q(K\odot H)Q=QHQ+O(q),\qquad \|K\odot H\|=O(r).
 \tag{4}
\]
Before ordinary centering on independent halves, the square
identity can include one-sided invariant ranks of size \(O(r)\).
For this 39-term dictionary there is a stronger statement after
conditioning each half to have six distinct labels. Collecting
all ordered coefficient products, every nonzero one-sided
symmetric difference is a pair (thirty such terms, total absolute
coefficient mass \(8/25\)). Its raw trace is then exactly \(-q\).
Consequently the full covariance on the fixed induced-half chart
is \(K\odot H^2=\sigma K+O(q)\). This full-norm statement is not
asserted before that conditioning.

With \(t=12/5\), \(\eta=1/100\), the leading linear coefficient is
\[
 \lambda={2t\over1+\eta+t^2\sigma}={12000\over5021}.
 \tag{5}
\]
The checker proves the 56-dimensional rational realified gate
\[
 M_{\rm chamber}+\lambda C_{\rm chamber}
                         +{5413\over1000}I\succ0.
 \tag{6}
\]
It also proves the separate coefficient orders
\[
 C_{\rm core}\succeq-{7\over100}I,\qquad
 C_{\rm mixed}\succeq-{21\over100}I.
 \tag{7}
\]
The actual mean-frame bounds from the 51 proof are \(16+O(r)\)
and \(1+O(r)\). Hence the invariant chamber coefficient is at most
\[
 \lambda\left(16\,{7\over100}+{21\over100}\right)
       <{16\over5}<{5413\over1000}.
 \tag{8}
\]
This checks the complete chamber operator, not only a nonzero
additive-frequency compression.

## 3. Layer reference and quadratic operator factorization

At the layer cut, the independent half is the product of two
uniform directed cyclic triangles, on bases
\(\mathcal A=\{0,2,4\}\) and \(\mathcal B=\{1,3,5\}\).
The actual half conditions their six labels to be distinct, with
probability \(1+O(q)\).
Each component has soft accepting kernel \(\Phi\), whose exact
cross graph is the six-cycle from the inherited L21 proof.
It has uniformly bounded row and column squared norms. Its expansion is
\[
 \Phi=J+rFMF^*+E,\qquad \|E\|=O(q),\qquad
 M=\begin{pmatrix}iD_0&-I_3\\-I_3&0\end{pmatrix}.
 \tag{9}
\]
There are three coordinate evaluations and three normalized
two-label star arms. The six omitted constant pair means contribute
\(+6qJ\), included in \(E\). The full actual common frame has
Gram \(I+O(r)\) on mean-zero auxiliary labels.
No entry of \(M\) connects two higher-star arms.

The old independent root is \(\Phi_{\mathcal A}\otimes
\Phi_{\mathcal B}\). For each retained trace, each layer support
has at least three labels and meets **both** triangle components
in one or two labels. This exact property is checked from (1).

For a pair of traces, use auxiliary labels \(s,t\) and split
off \(s=t\). The off-diagonal kernel is
\[
 {1\over q}\,\mathbb E_{s\ne t}B_{st}\otimes D_{st},
 \tag{10}
\]
where \(B,D\) are the two component accepting kernels modulated
on their input and output by the raw score characters.
Operator Cauchy--Schwarz now uses
\(\mathbb E BB^*\) and \(\mathbb E D^*D\).
Thus the required two small raw maps are the **output** support
product in component \(\mathcal A\) and the **input** support
product in component \(\mathcal B\), or the reverse orientation.
This crossed condition is different from the chamber swap's
two-output-core condition.

The exact enumeration gives 1437 cases in the first orientation and
84 in the second. Every raw product has two nonempty supports whose
union has at least two coordinates, so its off-diagonal norm is
\(O(q)\). Compression to the actual cyclic triangle costs only
its density \(8/(1-q^2)\). The positive Gram Schur argument,
using the bounded row/column squares of \(\Phi\), proves that
(10) is \(O(q)\), with the shared \(s,t\) retained throughout.

On the auxiliary diagonal cancel repeated roots. A raw trace with
nonempty supports on both layer halves costs \(O(q)\).
If the output support meets component \(\mathcal A\) and the input
support meets \(\mathcal B\), the one-auxiliary version of the crossed
argument has two raw norms \(O(r)\), proving this directly; the
opposite orientation is identical.

The only remaining placement has both supports entirely in the
same component. For that component expand (9). The rank term has
norm \(O(q)\), and \(E\) times a raw star cross-kernel is \(O(q)\)
by its bounded-row Schur factorization. In each leading star edge
at least one endpoint is a coordinate evaluation. The higher/raw
star product has an \(O(1)\) exceptional diagonal image and an
\(O(r)\) remainder; the evaluation/raw star has \(e_0\) image
\((\psi_S(x_i)-m_S)/\sqrt{p-1}=O(r)\).
The old factor \(r\) therefore gives \(O(q)\).
When both score supports are singletons, the raw trace is
\(1_{x_i=y_j}-q\). The constant term costs \(O(q)\), and the
equality kernel has positive row/column mass \(O(q)\), since
\(\Phi\) has bounded density. This also keeps the coincident
same-base case.

One-sided differences are handled as bounded invariant functions
of size \(O(r)\) multiplying the old \(K-J=O(r)\), after ordinary
centering. More strongly, the same collected pair identity holds
at this cut: after six-distinct-half conditioning all one-sided
terms are exactly \(-q\). Hole terms cost \(O(q)\). Thus (4)'s
quadratic identity, and the full induced-half covariance just
stated, hold at the layer cut as well.

## 4. The linear layer term

Expand the two components of (9). The rank/rank term is the raw
score itself. For one leading component star and one rank,
transform the old feature in the active component, retain the
shared score label, and apply the raw star in the other component.
Both half maps have norm \(O(r)\); the scalar old \(r\) cancels
the score normalization \(1/r\). These terms cost \(O(q)\).

For two component stars, the remaining scalar is \(r^2/r=r\).
On each half the raw triple feature is a product of one old arm
from each triangle and the two score characters. Its norm is
always \(O(1)\). If both old arms are coordinate evaluations,
at least one score leaf remains free because the half support
has size at least three. The remaining Paley transform gives
\(O(r)\).

Every component edge in (9) has a coordinate endpoint. Hence an
endpoint with two higher arms is opposite an endpoint with two
coordinates, and is already covered. The only potentially
unbounded-order pairing is coordinate/higher against higher/coordinate.
If either selected coordinate is outside its singleton score
support, or its component score has two leaves, a free transform
again gives \(O(r)\). Otherwise the higher arm is paired with
the identical two-leaf raw score; split off its exceptional
constant \(e_0\) image. Single remainders cost \(O(r)\).
The double exceptional term is precisely the shared-label
evaluation contraction from the chamber proof: delta terms
vanish at \(\chi(0)\), and the residual probability operator is
\(qQ/(p-1)\). It has no order-\(r\) contribution.

For \(E\otimes\)star, retain the shared old and score labels.
The two star/raw product maps have bounded norm; apply \(E\)
fiberwise between them. Its cost after the old \(r\) and score
\(1/r\) cancel is \(O(q)\).
For \(E\otimes J\), the passive raw star on each side contributes
\(r\), giving \(O(\|E\|r)\). Finally
\(E\otimes E\) costs \(O(\|E\|^2/r)\).
This proves the linear identity and full \(O(r)\) norm in (4)
at the layer cut.

## 5. Layer invariant means and exact spectral order

The leading nontrivial-translation matrix is the full twelve-edge
layer star matrix plus \(\lambda C_{\rm layer}\).
The checker proves the exact 54-dimensional rational gate
\[
 M_{\rm layer}+\lambda C_{\rm layer}
                                  +{219\over100}I\succ0.
 \tag{11}
\]

For invariant means, group score arms by their support in one
triangle. Only its three singleton and three pair supports occur.
On mean-zero labels their normalized common frame has Gram
\(I+O(r)\). Their constant images are zero for singletons and
the constant \(-q\) for pairs, adding only \(3q^2J\) before
normalization. Hence the full raw six-arm synthesis has norm
\(r(1+O(r))\).
For every fixed injective opposite triangle, its distinct support
characters have label Gram \(I+O(r)\), by the repeated-root
Weil estimate. Conditional grouping therefore proves that the
complete score mean-frame Gram is \(I+O(r)\).
There are no pure-triangle score arms in this dictionary.
Actual-half conditioning costs \(1+O(q)\).

The checker proves
\[
 C_{\rm layer}\succeq-{21\over100}I,\qquad
 \lambda\,{21\over100}<1<{219\over100}.
 \tag{12}
\]
The old invariant centered layer operator is \(O(q)\).
Thus the invariant sector cannot govern (11).

## 6. Physical deletion and new actual marginals

At either type of cut every retained half support has at least
three distinct labels. Complete cancellation on a cross-collision
stratum therefore needs at least three equalities, with row/column
mass \(O(q^3)\). Away from this exceptional event each raw score
is uniformly bounded; everywhere it is \(O(1/r)\).
The positive collision majorants consequently price both linear
and quadratic deletions by \(O(q)\). Internal half conditioning
and the old scalar normalizer have factors \(1+O(q)\) and
\(1+O(r)\), respectively.

The physical weight (2) is uniformly bounded and at least \(1/100\).
The full identities above give a marginal \(g\) at each cut with
positive upper/lower bounds and \(\|g-1\|_2=O(r)\).
The inverse-marginal congruence is the same weighted affine-Gram
argument as in the 51 theorem. The exact constant completion
\[
 g\otimes g+QK_wQ-(g-1)\otimes(g-1)
 \tag{13}
\]
keeps the first term positive and charges the last only by \(O(q)\).
Every order-\(r\) feature changes by \(O(r)\) under the multiplier
\(g^{-1/2}\), so its operator changes by \(O(q)\).
Equations (6), (8), (11), and (12) prove (3).

The global construction still requires explicit finite constants,
fixed-reference lower/positive prices and changed-law marginal,
range and restoration ledgers. Those are not consequences of the
asymptotic theorem or of the exact leading PSD gates.
