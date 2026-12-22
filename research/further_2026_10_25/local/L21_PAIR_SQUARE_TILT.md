# A finite layer-cut bound for the individual pair-square law

This result concerns the same positive, chamber-invariant law
used in the finite L20 proposal. It supplies the other (layer) cut,
relative to its **fixed uniform induced half measure**. It does not
by itself certify the complete global construction or an exponent.
All measures and operator norms use probability normalization.

Let \(p\equiv3\pmod4\), \(q=p^{-1}\), \(r=\sqrt q\). The formulas below
are valid for \(p\ge2^{32}\); their feature-frame premise is already
valid for \(p\ge2^{20}\). A directed cyclic triangle is
\(x_0\to x_1\to x_2\to x_0\). Write \(\mu\) for its uniform law and
\[
 d_\mu=\frac8{1-q^2},\qquad D=\frac4{1+q}.
\]
Thus \(d_\mu\) is its density relative to three independent uniform
labels. Given two of its vertices, the third is uniform on exactly
\((p+1)/4\) labels, so its conditional density is \(D\).

There are two independent cyclic components. Their layer half is
\(\mu\otimes\mu\); let \(\nu\) be its conditioning on all six labels
being distinct, and write \(h\) for this conditioning probability.
Then \(h\ge h_-=1-9q\). At this cut each of the three physical A scores
selects one vertex from each component, at the same base on both
layers. If these two selected labels are \(a,b\) on one half and
\(c,d\) on the other, put
\[
 H=\frac1r\,\mathbb E_s
       \chi(s-a)\chi(s-b)\chi(s-c)\chi(s-d).
\]
It is a positive Gram kernel. The multiplier is
\[
 w=\frac13\sum_{j=0}^2(1+H_j)^2.
\]
The physical old root is the uniform accepting injective twelve-label
law, and its new probability law is proportional to the old law times
\(w\).

## The cyclic component

Let \(D_0\) be the skew adjacency matrix of a directed three-cycle and
\[
 \Phi(x,y)=\prod_{i\ne j}
       (1+(D_0)_{ij}\chi(y_j-x_i)),\qquad N=\Phi-J.
\]
There are six edges, six two-edge stars, and 51 other nonempty
character masks. Every one of the latter masks has a two-matching.
The induced graph on its two chosen vertices on each side is either
a matching or a three-edge path: the six-cycle contains no \(K_{2,2}\).
The matching has norm \(q\). The path is a Paley transform, a
diagonal contraction, and a second Paley transform, and also has norm
at most \(q\). Fixing the other vertices only inserts one-variable
contractions. Cauchy--Schwarz over those fixed vertices and congruence
to \(\mu\) therefore give a total remainder norm at most
\(51d_\mu q\).

For the leading terms use the three coordinate isometries \(V_i\)
and the three mean-zero pair-star maps \(W_{\{j,k\}}/r\). Their common
Gram is bounded by \((1+5r)I\) on \(p\ge2^{20}\). Here are explicit
bounds sufficient to verify that assertion:
\[
 \begin{aligned}
 \|V_i^*V_j\|&\le r\sqrt{1+q}/(1-q),\\
 \|V_i^*W_S\|/r&\le2q/(1-q) &&(i\in S),\\
 V_i^*W_{\{0,1,2\}\setminus\{i\}}/r&=-rI,\\
 \|W_S^*W_T\|/q&\le(3q+\sqrt3\,r)/(1-q) &&(S\ne T).
 \end{aligned}
\]
The last inequality is the actual common-star Gram lemma with the
conditional density \(4/(1+q)\le4\). For the exact third identity,
condition on \(x_i=a\). The other two vertices lie on opposite sides
of \(a\), so their character product at auxiliary label \(a\) is
\(-1\). Negating about \(a\) and swapping those two vertices exchanges
the two nonzero difference classes and preserves the triangle law.
Their conditional product mean is consequently zero off \(a\);
adding the pair mean \(q\) gives the displayed operator on mean-zero
label inputs. The diagonal pair Gram is at most the identity.
The two possible off-diagonal row sums are
\[
 2r\sqrt{1+q}/(1-q)+4q/(1-q)+r,\qquad
 4q/(1-q)+r+2(3q+\sqrt3r)/(1-q),
\]
both at most \(5r\) on the stated domain.

The complete leading coefficient matrix is
\[
 M=\begin{pmatrix}iD_0&-I_3\\-I_3&0\end{pmatrix},
 \qquad
 \|M\|=\kappa=\frac{\sqrt3+\sqrt7}{2}.
\]
Its characteristic polynomial is
\((z^2-1)(z^4-5z^2+1)\). Since each pair-star coefficient is \(-1\)
and the uncentered pair mean is \(-q\), the six stars leave
**\(+6qJ\)**, not \(-6qJ\). Thus, with
\[
 b=6+51d_\mu,\qquad
 n=\kappa(1+5r)r+bq,
\]
we have
\[
 \|N\|\le n,\qquad \|N1\|_2\le bq.                 \tag{1}
\]
These are bounds on the soft component in its uniform triangle chart;
no actual-marginal identification is used.

## The two one-component terms

Expand \(\Phi\otimes\Phi=J\otimes J+N\otimes J+
J\otimes N+N\otimes N\). The first term times \((1+H)^2\) is
positive semidefinite, since \(H\) is a positive Gram kernel.

For \(N\otimes J\), retain the auxiliary label(s) and apply the passive
component's selected-coordinate map. The one-label map
\(s\mapsto\chi(s-b)\) has norm \(r\). The two-label map
\((s,t)\mapsto\chi(s-b)\chi(t-b)\) has squared norm exactly
\(q(1-q)\): its Gram on the output label is the pointwise square of
the Paley Gram. Multiplication by the active component's character
factors is a contraction. Consequently, both in upper and lower
operator order, the absolute price is
\[
 n\,d,\qquad d=1+2r+(1-q)=2+2r-q.                 \tag{2}
\]
The other component has the same price. This is a factorization
through the auxiliary space, not a bound for arbitrary Schur
multipliers.

## The two-component remainder with the selected score retained

In each of the \(63^2\) character monomials of \(N\otimes N\), choose
one cross edge from each component. No cross edge joins the same
base to itself. Hence each chosen edge has at most one endpoint
among the four selected score labels.

Fix the other two vertices of each of the four triangles. On the
remaining four variables, all other character factors are
one-variable contractions. If the two retained score endpoints lie
on opposite sides, perform one Paley transform, multiply by the
bounded function of those two endpoints, and perform the second
Paley transform. If they lie on the same side, use tensor Paley
followed or preceded by that multiplication. This proves the
unconditioned norm \(q\|F\|_\infty\) for any multiplier \(F\) depending
on the four score labels, with the fixed labels treated as parameters.
The conditional triangle densities cost \(D^2\), not \(d_\mu^2\).
Cauchy--Schwarz over the passive oriented pairs recovers the original
triangle energies.

On four distinct score labels, the even-degree Weil bound gives
\(|H|\le2+r\), so \(F=(1+H)^2\) is bounded by \((3+r)^2\).
The strict four-score mask is part of this bounded multiplier.
No other cross-injectivity mask is removed inside a norm. Therefore
the two-component remainder costs
\[
 C_{\rm nn}q,\qquad C_{\rm nn}=3969D^2(3+r)^2.     \tag{3}
\]

## Collision prices and normalization

On the six-distinct half, the four selected cross coincidences have
either exactly one common label or equal unordered selected pairs.
In the first case \(|H|\le2r\); before conditioning the input half,
the union of four equality kernels has row and column mass at most
\(4q\) under \(\mu\otimes\mu\). In the second case
\(H=(1-2q)/r\), and the two pair-equality kernels have mass at most
\(2q^2\) in that same unconditioned input measure. The common factor
\(h^{-1}\) in (10) pays the input-half conditioning. Since
\(|J+N\otimes J+J\otimes N|=|\Phi_1+\Phi_2-1|\le127\),
their deletion costs at most
\[
 C_{\rm sc}q,\qquad
 C_{\rm sc}=127\{4(1+2r)^2+2(1+r)^2\}.            \tag{4}
\]

For the remaining collisions, first note the positive component row
bound
\[
 M_\Phi=d_\mu(1+q)^3.                            \tag{5}
\]
Indeed each of its three two-edge column factors has uniform mean
\(1+q\). Given a selected input coordinate, the conditional density
of the other two triangle coordinates is still \(d_\mu\). A fixed
column factor is at most four, so a cross-component equality costs
at most
\(4d_\mu^2(1+q)^5q\).
A same-component equality at different bases makes \(\Phi\)
identically zero: the third base supplies a contradictory directed
edge. A same-base twin equality costs at most \(64M_\Phi q\).
After the four selected-score coincidences have been removed, the
remaining events are four twin equalities and sixteen
cross-component equalities. Since their score is now bounded, their
positive row-and-column price is
\[
 C_{\rm cr}q,\qquad
 C_{\rm cr}=
  [256M_\Phi+64d_\mu^2(1+q)^5](3+r)^2.            \tag{6}
\]
This argument uses positive row bounds for the actual deleted
kernels; it does not assert Schur monotonicity for signed kernels.
Put \(C=C_{\rm nn}+C_{\rm sc}+C_{\rm cr}\).

A coarse lower bound for the old raw physical mass in the induced
half chart is
\[
 Z_-=(1-bq)^2-
 q[18M_\Phi^2+384M_\Phi+72d_\mu^2(1+q)^5].        \tag{7}
\]
There are eighteen cross-component coincidences internal to the two
halves, six twin coincidences across the cut, and eighteen
cross-component coincidences across the cut. The twelve remaining
cross equalities vanish as above. Dividing by the half-conditioning
factor \(h^2\le1\) can only increase this lower bound.

For the tilt normalizer, before cross-component injectivity the two
cyclic \(K_{2,2,2}\) components are independent. Each selected twin
pair is exactly uniform distinct. Thus
\[
 \mathbb EH=qr,\qquad
 m_2:=\mathbb EH^2=(1-2q)^2+
                  \frac{q(1-3q)^2}{1-q}.        \tag{8}
\]
The probability of a cross-component collision is at most \(36q\).
Away from equal selected pair sets, \(|H|\le2+r\); the equal-set
probability is \(2q^2/(1-q)\). It follows that, under the physical
old root,
\[
 |\mathbb EH|\le
 u_H=\frac{q[72+37r+2r/(1-q)]}{1-36q},
\]
and
\[
 \mathbb EH^2\ge m_2-
 36q(2+r)^2-\frac{2q(1-2q)^2}{1-q}.
\]
The subtracted second moment is positive on the stated domain, so
discarding its conditioning denominator is in the correct direction.
Consequently set
\[
 Z_{w,-}=1+m_2-36q(2+r)^2-
          \frac{2q(1-2q)^2}{1-q}-2u_H,\qquad
 M_-=Z_-Z_{w,-}.                               \tag{9}
\]
All displayed denominators and \(Z_-,Z_{w,-},M_-\) are positive.

Combining (1)--(9), the mass-normalized tilted root operator \(T_w\)
on \(L^2(\nu)\) satisfies
\[
 T_w\ \ge -g_{21}(p)rI,\qquad
 g_{21}(p)=\frac{2nd+Cq}{h_-M_-r}.              \tag{10}
\]
The same bound holds for the average of the three squares. In
particular \(g_{21}(p)\to\sqrt3+\sqrt7<4.378\).

## A positive full-norm bound for tensor inflation

The following deliberately coarse bound avoids reusing the old
positive price after the tilt. Put
\[
 C_{\rm in}=127[9(3+r)^2+2(1+r)^2],\quad
 c_0=\frac4{1-q}+2q,
\]
\[
 \delta=\frac{q[\,C+C_{\rm in}+910+4b/h_-\,]}
                    {h_-M_-},\qquad
 c=\frac{2r+c_0q+(2nd+Cq)/h_-}{M_-}.             \tag{11}
\]
Then \(\|Q_\nu T_w1\|_2\le\delta\) and
\(\|Q_\nu T_wQ_\nu\|\le c<1\).

Here is the row calculation. On a six-distinct output half the
unconditioned base row is the constant
\(1+(1-2q)^2+q^3\). The linear \(H\) row of \(N\otimes J\) is exactly
zero. For its square row, integration of the passive selected
coordinate gives the bracket
\[
 \mathbb E_s[\chi(s-a)^2\chi(s-c)^2\chi(s-b)^2]
 -\left(\mathbb E_s\chi(s-a)\chi(s-c)\chi(s-b)\right)^2.
\]
Because \(a\ne b\), this differs from one by at most \(7q\), including
the cases \(c=a,b\). Since \(|N|\le65\), the error is at most \(455q\).
The two components' unweighted and squared rows therefore cost
\(4bq/\sqrt h+910q\). Removing the nine forbidden input-half
coincidences costs \(C_{\rm in}q\), by the same ordinary/equal-pair
split as in (4). The remaining three operator errors cost \(Cq\).
Replace \(\sqrt h\) by the smaller \(h_-\), divide by \(h_-\), and
normalize by \(M_-\); projection off constants proves the first
claim in (11).

For the centered norm, the selected pair marginal under \(\nu\) is
uniform distinct. This follows from square-affine invariance and
interchange of the two cyclic components (with their cyclic vertex
names matched). Hence the centered base square has norm at most
\(2r+c_0q\), by the exact distinct-pair auxiliary-diagonal splitting.
The two one-component terms cost \(2nd/h_-\), and the remaining
errors cost \(Cq/h_-\). This proves the second claim.

The exact constant block of \(T_w\) is
\(\left(\begin{smallmatrix}1&u^*\\u&B\end{smallmatrix}\right)\).
The scalar Schur complement therefore gives the full upper bound
\[
 T_w\le(1+B_{21}(p)q)I,\qquad
 B_{21}(p)=\frac{\delta^2}{q(1-c)}.              \tag{12}
\]
Equations (10) and (12), together with their explicit domain gates,
are compatible inputs for prime-product inflation in this fixed
induced-half chart. Any further actual-marginal conversion or
global completion remains a separate interface.

## Uniform endpoint prices

For a price to be used at every \(p\ge X\), the executable uses the
following positive monotone enlargements, rather than assuming that
every displayed exact expression is monotone:
\[
 D\le4,\qquad d\le d_+=2+2r,\qquad
 Z_{w,-}\ge Z_{w,*}:=
 2-4q-36q(2+r)^2-\frac{2q}{1-q}-2u_H.
\]
The last inequality follows from \(m_2\ge1-4q\) and
\((1-2q)^2\le1\). Let \(C_*\) replace \(D\) by four in \(C\),
and \(M_*=Z_-Z_{w,*}\). The exported negative price is
\[
 g_{21,*}=
 \frac{2[\kappa(1+5r)+br]d_++C_*r}{h_-M_*}.
\]
For the positive price use (11) with \(C_*,d_+,M_*\), and write it as
\[
 B_{21,*}=
 \frac{q[\,C_*+C_{\rm in}+910+4b/h_-\,]^2}
      {h_-^2M_*^2(1-c_*)}.
\]
All numerators are positive and nondecreasing in \(q,r\).
On the gated domain \(bq<1\), \(Z_-\) and \(Z_{w,*}\) are positive
and nonincreasing in \(q,r\). Thus every displayed upper price is
nondecreasing in \(q,r\), and evaluation at \(q=1/X,r=1/\sqrt X\)
is valid uniformly for all \(p\ge X\). The exact pointwise formulas
remain valid; the endpoint enlargements avoid relying on the
opposite monotonicity of \(4/(1+q)\).

## Verification and provenance

The adjacent standard-library checker reconstructs the physical
triangle and layer geometry, all 64 component masks, the exact
leading matrix polynomial, the selected-endpoint condition, the
vanishing off-base collisions, the conditional completion counts,
and the distinct-pair moments. Its endpoint tables use rational
outward square-root bounds. Finite checks support the displayed
uniform arguments; they do not replace them.

The common-star Gram lemma is the proved
GENERAL_STAR_FRAME result in the frozen advance record. The
two-Paley selected-score factorization was independently reviewed
by the envelope worker, and the component matrix/frame and
nonstar extraction by the upper worker. The upper worker caught
the harmless scalar-star sign, which is explicitly corrected above.
