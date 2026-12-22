# Explicit fixed-half layer prices for the 39-trace law

This note supplies a finite **layer-cut** interface for the physical
law in COHERENT_39_ALL_CUTS.md. The parameter is fixed at
\(t=12/5\), the positive floor at \(\eta=1/100\), and
\(\sigma=13/75\). All operator prices use the **fixed uniform
six-distinct induced layer half**, not the changed actual marginal.
The chamber price and global completion remain separate.
The domain is \(p\ge2^{32}\), \(p\equiv3\pmod4\).

Write \(q=p^{-1}\), \(r=\sqrt q\), and put
\[
 L=13/5,\quad z=1+\eta+t^2\sigma=5021/2500,\quad
 h=1-9q,\quad d={8\over1-q^2},\quad M=d(1+q)^3,
 \quad \Gamma=1+1000r.
 \tag{1}
\]
The finite triangle premises, with independent exact replay, are
analytic/FINITE_TRIANGLE_PRODUCTS.md and its checker.
Their stronger frame bounds \(1+182r\) and \(1+16r\) imply the
common enlargement \(\Gamma\).

## 1. Component and linear remainder constants

For one actual cyclic triangle,
\[
 \Phi=J+rFM_0F^*+E,\qquad
 \|E\|\le500q,\quad \|F_i\|\le1,\quad
 \|rFM_0F^*\|\le\kappa(1+5r)r,
 \quad\kappa={\sqrt3+\sqrt7\over2}.
 \tag{2}
\]
The inherited mask proof has remainder \((6+51d)q<500q\).
There are twelve directed coefficient entries in \(M_0\):
six coordinate/coordinate and six coordinate/pair, with no
pair/pair edge. Also
\[
 \|\Phi\|<2,\qquad
 \sup_x\int\Phi(x,y)^2\,dy,\ 
 \sup_y\int\Phi(x,y)^2\,dx\le64M<600.
 \tag{3}
\]
The square bound follows from \(0\le\Phi\le64\) and the
positive row bound \(M=d(1+q)^3<9\).
Expanding two components gives
\[
 K_{\rm soft}=J+rF_{\rm old}M_{\rm old}F_{\rm old}^*+E_0,
 \qquad \|E_0\|\le1100q,
 \tag{4}
\]
since \(1000+[\kappa(1+5r)+500r]^2<1100\).

For clarity the following deliberately enlarged product constants
are used, all supplied by the finite triangle module.
A normalized pair star times a raw singleton/pair star has a
remainder at most \(100r\) after its exceptional \(e_0\) image is
removed; that image is constant and at most two for a pair input.
A raw singleton input gives a whole product at most \(100r\).
A coordinate times a raw pair has norm at most \(4r\).
Every full product has norm at most two.

For one of the 39 physical raw traces, the proof of the linear
identity in COHERENT_39_ALL_CUTS.md has the following finite ledger.
All entries are coefficients of \(q\):

* The 24 one-component leading-star terms cost at most \(24\cdot4\).
* Of the 144 two-component star terms, 126 have a free evaluated
  leaf and cost at most ten each. The remaining eighteen have
  coordinate/pair against pair/coordinate. Their product remainder
  is at most \(400r+10000q+8q^2<500r\); the last term is the exact
  double-\(e_0\) evaluation contraction. Thus they cost at most
  \(18\cdot500\).
* The 24 \(E\)/star placements cost at most
  \(24\cdot4\cdot500\).
* The two \(E\)/rank placements cost \(1000r\).
  The \(E\)/\(E\) placement costs \(250000r\).

Their sum is below \(100000\) on the domain. The free-leaf constant
ten includes the two actual triangle density factors: their
square-root product is \(d<9\). The exceptional pair image is
constant on a cyclic triangle; all nonconstant pieces are included
in the \(100r\) remainder.
Therefore, after summing coefficients of absolute mass \(L\),
\[
 \|K_{\rm soft}\odot H-H\|\le260000q.
 \tag{5}
\]
This is a full-norm estimate before physical deletions.

## 2. Full covariance, including the collected diagonal

The exact crossed-CS enumeration gives 1521 valid pairs.
Each raw two-auxiliary map has norm at most \(3kq\), where
\(k=1\) for a matching/path and \(k=2\) for identical pair supports.
Using (3), the crossed operator CS bound is at most
\(600\cdot9\cdot4\,q=21600q\) per ordered trace pair.
The sum of absolute coefficient products is \(L^2=169/25\).

For a raw auxiliary-diagonal trace with nonempty supports on both
sides, the crossed one-label argument costs at most \(2400q\)
when the supports meet opposite components.
When both supports lie in the same component, expand (2).
The rank term costs \(4q\), its twelve star entries at most
\(12\cdot200q\), and \(E\) at most \(500q\). Multiplication by
the other component of norm below two gives less than \(6100q\).
The exceptional higher/raw product is paired with an evaluation
whose \(e_0\) image is \(O(r)\), as in the exact asymptotic proof.
Two singleton supports instead give \(1_{x=y}-q\); its equality
part costs at most \(64q\), already below the stated bound.

An additional exact coefficient check is useful here. After collecting
all ordered trace pairs, every nonempty **one-sided** symmetric
difference is a two-element support. There are thirty at the layer
cut, of total absolute coefficient mass \(8/25\).
Their raw trace on a strict half is exactly \(-q\).
Consequently there are no unpriced one-sided \(O(r)\) ranks.
The repeated-root hole terms cost at most \(32L^2q\), using
\(\|K_{\rm soft}\|<4\) and at most eight roots.
The sum
\[
 21600L^2+6100L^2+32L^2+4(8/25)<200000
 \tag{6}
\]
therefore proves the following **full** covariance bound after
conditioning both six-label halves to be distinct. Write \(K_\nu\)
for the unchanged soft kernel in that fixed induced-half chart:
\[
 \|K_\nu\odot H^2-\sigma K_\nu\|
 \le200000q/h.
 \tag{7}
\]
The off-diagonal, two-sided diagonal and hole remainders were bounded
before conditioning, and their compression costs \(1/h\). The
collected one-sided terms are evaluated only after conditioning:
then their pair trace is exactly \(-q\), and
\(\|K_\nu\|\le4/h\) pays their stated coefficient.
Before this conditioning, a pair spanning the two triangles has
trace \(1_{x_i=x_j}-q\), so no full \(O(q)\) bound for that
unconditioned one-sided rank is asserted. The operator factorization
never deletes a cross-injectivity mask.

## 3. Physical collision costs

On the two six-distinct halves, twelve off-base same-component
cross equalities make the root identically zero. The remaining
six twin and eighteen cross-component equalities have positive
Schur majorant
\[
 D_\times={q\over h}
       [384M+72d^2(1+q)^5].
 \tag{8}
\]
These are the inherited conditional row bounds in
further_2026_10_25/local/L21_PAIR_SQUARE_TILT.md.

There are twelve degree-six, twenty-four degree-seven and three
degree-eight traces, all with absolute coefficient \(1/15\).
Away from complete character-root cancellation their respective
bounds are \(4+r,6,6+r\). Cancel repeated roots first; the lost
root evaluations do not exceed the reduction in the Weil bound.
Thus the weighted sum is bounded by
\[
 B=14+r,\qquad W=\eta+(1+tB)^2
 \tag{9}
\]
bounds the positive weight on every nonexceptional collision stratum.

Complete cancellation needs at least three cross identifications.
There are at most
\(\binom63^2 3!=2400\) three-matchings. The input-half density
relative to its full cube is at most \(d^2/h\), and the old raw
root is at most \(64^2=4096\). Hence the exceptional positive
row/column mass is at most
\[
 {9830400d^2\over h}\,q^3.
 \tag{10}
\]
Everywhere \(|H|\le L/r\). Paying the full exceptional weight in
addition to the ordinary union bound is conservative. Define the
coefficient
\[
 C_{\rm exc}={9830400d^2\over h}
   \{(1+\eta)q^2+2tLqr+t^2L^2q\}.
 \tag{11}
\]
The total physical weighted deletion norm is at most
\[
 q\left\{{W\over h}[384M+72d^2(1+q)^5]+C_{\rm exc}\right\}.
 \tag{12}
\]
Multiple collisions are already included by these positive unions.

## 4. A centered finite leading operator and scalar completion

The raw higher-star means are retained in the leading operator.
On the actual half, their mean-frame Gram and the nonconstant
star frame are at most \(\Gamma\).
For each of its fifteen mean arms \(m_S/r\),
\[
 |\mathbb E_\nu m_S/r|\le100q/h.
 \tag{13}
\]
One direct verification starts on the two independent triangles.
The mean is zero for support type \(1+2\), and \(q^2\) for \(2+2\).
Removing the nine cross-component equalities costs at most
\(27qr\), except for a complete two-pair cancellation of probability
at most \(18q^2\); its absolute trace is at most one.
Dividing by \(h\) proves the stronger
\((27+19r)q/h\) after normalization by \(r\).
The coarser (13) is used in the executable gates.

Centering these fifteen mean arms changes \(2tH\) by less than
\(10q\) on \(p\ge2^{32}\). For example, use
\(\|M\|\le2\), \(\|C\|\le\sqrt{\sigma}<1/2\),
and \(\|M^*1\|\le400q/h\). The nonconstant auxiliary-star arms
already annihilate constants exactly by translation invariance.

Set
\[
 C={1100z+2tL\cdot100000+t^2\cdot200000+10\over h}
   +{W\over h}[384M+72d^2(1+q)^5]+C_{\rm exc}.
 \tag{14}
\]
The raw physical operator has the exact form
\[
 T_{\rm raw}=zJ+L_{\rm cen}+R,\quad
 L_{\rm cen}1=0,\quad \|R\|\le Cq,
 \tag{15}
\]
with
\[
 L_{\rm cen}\succeq-z\,{219\over100}\Gamma r\,I,\qquad
 \|L_{\rm cen}\|\le4z\Gamma r.
 \tag{16}
\]
The first order is the exact 54-dimensional leading gate plus
the separately bounded invariant means. The second follows from
\(\kappa+\lambda\sqrt{\sigma}<4\).
All compression costs for the remainders occur in (14), once;
the leading features are represented directly in the fixed
actual induced-half chart.

Let
\[
 m=z-Cq,\quad
 \delta={Cq\over m},\quad
 c={4z\Gamma r+Cq\over m}.
 \tag{17}
\]
Under the explicit gates \(m>0\), \(c<1\), normalization by the
actual raw mass gives a mass-one operator whose marginal defect
has \(L^2\) norm at most \(\delta\). Its full fixed-half prices are
\[
 g_{21}={z(219/100)\Gamma+Cr\over m}
                    +{C^2qr\over m^2},
 \qquad
 B_{21}={C^2q\over m^2(1-c)}.
 \tag{18}
\]
Indeed the centered lower block has the first negative price in
(18). Completing its constant block loses at most \(\delta^2\);
division by \(r\) gives the second term.
The upper Schur complement gives
\(T\preceq(1+B_{21}q)I\).
The exported variance is the normalized fixed-half quantity
\(\delta^2\), not an inverse-marginal-congruence price.

All coefficients in (1), (9), (11), and (14) increase with \(q,r\).
The denominators in (17)--(18) decrease on their positive gates.
Evaluation at \(p=X\) therefore gives a uniform price for every
prime \(p\ge X\). The checker uses rational outward square roots.

For a separate pointwise range interface, strict physical support
gives weight between \(\eta\) and \(W\). Thus the old marginal
density ratio is enlarged by at most \(W/\eta\). This coarse
statement does not assert pointwise new density \(1+O(r)\).
