module

public import Supplement.SelectedMiddleRootTiltPassiveMoments

/-! The single-component row before input conditioning, retaining the
pointwise error of the two passive squared scores. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.Labellings Sarkozy.PositiveRoots
open Passive Resummed.Prices
variable {p : ℕ} [Fact p.Prime]

private theorem row_error (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) triangle).Nonempty) (i j : Fin 3) (u : ℝ)
    (x : TT p) (hx : x.1 i≠x.2 j) :
    let t := graphLaw triangle hn
    |(t.product t).expect (fun y => (phi x.1 y.1-1)*(1+u*productScore i j x y)^2) -
      (1+u^2)*t.expect (fun y => phi x.1 y-1)|≤455*u^2*(1/(p:ℝ)) := by
  let t := graphLaw triangle hn
  let U := FiniteLaw.uniform (ZMod p)
  let W (v : T p) := t.expect (fun z => (1+u*productScore i j x (v,z))^2)
  let N (v : T p) := phi x.1 v-1
  have price (v : T p) : |W v-(1+u^2)|≤7*u^2*(1/(p:ℝ)) := by
    let S (d : ZMod p) := pairScore (x.1 i,x.2 j) (v i,d)
    have ⟨h₁,h₂⟩ := Passive.score_moments h3 w hx (v i)
    change U.expect S=0 at h₁
    change |U.expect (fun d => S d^2)-1|≤7/(p:ℝ) at h₂
    have expr : W v=1+2*u*U.expect S+u^2*U.expect (fun d => S d^2) := by
      change t.expect (fun z => (1+u*S (z j))^2)=_
      rw [PartV.graphLaw_vertex_uniform triangle hn j (fun d => (1+u*S d)^2)]
      have e (d : ZMod p) : (1+u*S d)^2=1+(2*u)*S d+u^2*S d^2 := by ring
      simp only [e,FiniteLaw.expect_add,FiniteLaw.expect_const,FiniteLaw.expect_const_mul,U]
    rw [expr,h₁,mul_zero,add_zero,show 1+u^2*U.expect (fun d => S d^2)-(1+u^2)=u^2*(U.expect (fun d => S d^2)-1) by ring,
      abs_mul,abs_of_nonneg (sq_nonneg u)]
    exact (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)).trans_eq (by ring)
  have hnabs (v : T p) : |N v|≤65 := abs_le.mpr ⟨by dsimp only [N]; linarith only [phi_nonneg x.1 v],
    by dsimp only [N]; linarith only [phi_le_64 x.1 v]⟩
  have e : (t.product t).expect (fun y => (phi x.1 y.1-1)*(1+u*productScore i j x y)^2)-
      (1+u^2)*t.expect N=t.expect (fun v => N v*(W v-(1+u^2))) := by
    rw [FiniteLaw.expect_product,←FiniteLaw.expect_const_mul,←FiniteLaw.expect_sub]
    apply t.expect_congr; intro v; dsimp only; rw [FiniteLaw.expect_const_mul]
    dsimp only [W,N]; ring
  dsimp only
  rw [e]
  apply t.abs_expect_le_const
  intro v
  rw [abs_mul]
  exact (mul_le_mul (hnabs v) (price v) (abs_nonneg _) (by norm_num)).trans_eq (by ring)

noncomputable def componentRow (hn : (injLabellings (ZMod p) triangle).Nonempty) (x : T p) :=
  (graphLaw triangle hn).expect (fun y => phi x y-1)

noncomputable def baseRow (hn : (injLabellings (ZMod p) L21.cut.halfGraph).Nonempty) (x : Chart (ZMod p)) :=
  componentRow (triangle_nonempty hn) (charts x).1+componentRow (triangle_nonempty hn) (charts x).2

theorem soft_row (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) L21.cut.halfGraph).Nonempty) (j : Fin 3) (u : ℝ)
    (x : Chart (ZMod p)) (hx : good x) :
    |(softLaw hn).expect (oneComponent u j x) -(1+u^2)*baseRow hn x|≤910*u^2*(1/(p:ℝ)) := by
  let t := graphLaw triangle (triangle_nonempty hn)
  let c := charts (F:=ZMod p)
  let a := firstIndex j
  let b := secondIndex j
  have ne : (c x).1 a ≠ (c x).2 b := ((mem_half x).1 hx).2.2 a b
  let A (y : TT p) := (phi (c x).1 y.1-1)*(1+u*productScore a b (c x) y)^2
  let B (y : TT p) := (phi (c x).2 y.1-1)*(1+u*productScore b a (c x).swap y)^2
  have e (y : Chart (ZMod p)) : oneComponent u j x y=A (c y)+B (c y).swap := by
    have sw : productScore b a (c x).swap (c y).swap=productScore a b (c x) (c y) :=
      swapped ((c x).1 a) ((c x).2 b) ((c y).1 a) ((c y).2 b)
    unfold A B oneComponent tiltFactor
    rw [sw,←score_chart]; change (_+_)*_=(_)*_+(_)*_; exact add_mul _ _ _
  have flip : (softLaw hn).expect (fun y => B (c y).swap)=(t.product t).expect B := by
    change (softLaw hn).expect ((fun z => B z.swap) ∘ charts)=_
    rw [soft_expect]; simp only [t,FiniteLaw.expect_product]
    exact Cuts.expect_comm _ _ _
  have ea := row_error h3 w (triangle_nonempty hn) a b u (c x) ne
  have eb := row_error h3 w (triangle_nonempty hn) b a u (c x).swap ne.symm
  change |(t.product t).expect A - (1+u^2)*componentRow (triangle_nonempty hn) (c x).1|≤_ at ea
  change |(t.product t).expect B - (1+u^2)*componentRow (triangle_nonempty hn) (c x).2|≤_ at eb
  rw [(softLaw hn).expect_congr e,FiniteLaw.expect_add,flip,show (softLaw hn).expect (fun y => A (c y))=(t.product t).expect A from soft_expect hn A]
  rw [show (t.product t).expect A+(t.product t).expect B-(1+u^2)*baseRow hn x =
      ((t.product t).expect A-(1+u^2)*componentRow (triangle_nonempty hn) (c x).1)+
      ((t.product t).expect B-(1+u^2)*componentRow (triangle_nonempty hn) (c x).2) by unfold baseRow c;ring]
  exact (abs_add_le _ _).trans ((add_le_add ea eb).trans_eq (by ring))

/-- L² of the two unweighted active rows on the independent product law. -/
theorem base_row_norm (h3 : p%4=3) (hn : (injLabellings (ZMod p) L21.cut.halfGraph).Nonempty) :
    nrm (softLaw hn) (baseRow hn)≤2*b (Layer.dMu (1/(p:ℝ)))*(1/(p:ℝ)) := by
  let t := graphLaw triangle (triangle_nonempty hn)
  let R := componentRow (triangle_nonempty hn)
  let q := 1/(p:ℝ)
  let C := b (Layer.dMu q)*q
  have hq : 0≤q := by unfold q; positivity
  have hq1 : q<1 := (div_lt_one (by exact_mod_cast (Fact.out : p.Prime).pos)).2
    (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hd := Layer.dMu_nonneg hq hq1
  have hC : 0≤C := by unfold C b; positivity
  have nr : nrm t R≤C := by
    have h := (le_abs_self _).trans (Masks.component_row h3 (triangle_nonempty hn) R)
    have e : kernelForm t t (fun x y => phi x y-1) R (fun _=>1)=nrm t R^2 := by
      rw [kernelForm_one_right,nrm_sq_eq]; rfl
    rw [e] at h
    change nrm t R^2≤C*nrm t R at h
    by_contra! hh
    nlinarith only [h,mul_lt_mul_of_pos_right hh (hC.trans_lt hh)]
  let A (x : Chart (ZMod p)) := R (charts x).1
  let B (x : Chart (ZMod p)) := R (charts x).2
  have nA : nrm (softLaw hn) A=nrm t R := by
    unfold nrm ip
    change Real.sqrt ((softLaw hn).expect ((fun z : TT p => R z.1*R z.1) ∘ charts))=_
    rw [soft_expect,FiniteLaw.expect_product]
    simp only [FiniteLaw.expect_const,t]
  have nB : nrm (softLaw hn) B=nrm t R := by
    unfold nrm ip
    change Real.sqrt ((softLaw hn).expect ((fun z : TT p => R z.2*R z.2) ∘ charts))=_
    rw [soft_expect,FiniteLaw.expect_product]; dsimp only; rw [FiniteLaw.expect_const]
  apply (nrm_add_le (softLaw hn) A B).trans
  rw [nA,nB]
  have := add_le_add nr nr
  exact this.trans_eq (by dsimp only [C,q];ring)

end Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles
