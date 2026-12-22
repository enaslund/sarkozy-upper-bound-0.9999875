module

public import Supplement.SelectedMiddleRootTiltPinnedMasks

/-! Sum all 63² nonempty pairs of signed masks with the four-label score
multiplier in place. The strict mask is part of the multiplier throughout. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.Tilt.Resummed
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.Labellings Sarkozy.PositiveRoots
open Triangles Triangles.Passive Triangles.Masks Triangles.Pinned Prices
variable {p : ℕ} [Fact p.Prime]

/-- The score-bearing part of `strictTwo`, with its four distinct selected
labels. The unweighted tensor product is estimated independently. -/
noncomputable def scoreProduct (u : ℝ) (j : Fin 3) (x y : Chart (ZMod p)) : ℝ :=
  let a := labels j x
  let b := labels j y
  (phiEven x y-1)*(phiOdd x y-1)*
    (if a.1≠a.2 ∧ b.1≠b.2 ∧ ¬hits (selectedPins j) x y then tiltFactor u j x y-1 else 0)

private def strict (a b : ZMod p×ZMod p) := a.1≠a.2 ∧ b.1≠b.2 ∧
  a.1≠b.1 ∧ a.1≠b.2 ∧ a.2≠b.1 ∧ a.2≠b.2
private instance (a b : ZMod p×ZMod p) : Decidable (strict a b) := by unfold strict;infer_instance

private noncomputable def mult (u : ℝ) (a b : ZMod p×ZMod p) :=
  if strict a b then (1+u*pairScore a b)^2-1 else 0

private theorem mult_bound (w : WeilBound (ZMod p)) (u : ℝ) (hu : 0≤u) (a b : ZMod p×ZMod p) :
    |mult u a b| ≤ selected u (1/Real.sqrt (p:ℝ)) := by
  unfold mult
  split
  · rename_i he
    obtain ⟨a,b₀⟩ := a;obtain ⟨c,d⟩ := b
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := he
    have h := four_distinct_score w h₁ h₃ h₄ h₅ h₆ h₂
    rw [ZMod.card] at h
    let S := pairScore (a,b₀) (c,d)
    change |(1+u*S)^2-1|≤_
    rw [show (1+u*S)^2-1=2*u*S+u^2*S^2 by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*u),abs_of_nonneg (by positivity : 0≤u^2*S^2)]
    exact add_le_add (mul_le_mul_of_nonneg_left h (by positivity))
      (mul_le_mul_of_nonneg_left ((sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) h 2)) (sq_nonneg _))
  · rw [abs_zero]; unfold selected; positivity

private theorem swap_mult (u : ℝ) (a b : ZMod p×ZMod p) : mult u a.swap b.swap=mult u a b := by
  have e : strict a.swap b.swap ↔ strict a b := by unfold strict; simp only [Prod.fst_swap,Prod.snd_swap]; tauto
  unfold mult
  simp only [e,score_swap_first,score_swap]

omit [Fact p.Prime] in
private theorem selected_strict (j : Fin 3) (x y : Chart (ZMod p)) :
    ( (labels j x).1≠(labels j x).2 ∧ (labels j y).1≠(labels j y).2 ∧ ¬hits (selectedPins j) x y ) ↔
      strict (labels j x) (labels j y) := by
  have eq : hits (selectedPins j) x y ↔
      (labels j x).1=(labels j y).1 ∨ (labels j x).1=(labels j y).2 ∨
      (labels j x).2=(labels j y).1 ∨ (labels j x).2=(labels j y).2 := by
    classical
    simp only [hits,selectedPins,selectedSlots,mem_product,mem_insert,mem_singleton,
      labels,Prod.exists]
    aesop
  unfold strict;rw [eq];tauto

private theorem chart_mult (u : ℝ) (j : Fin 3) (x y : Chart (ZMod p)) :
    mult u (labels j x) (labels j y)=
      mult u (selectLabel (firstIndex j) (secondIndex j) (charts x))
        (selectLabel (firstIndex j) (secondIndex j) (charts y)) := by
  fin_cases j
  · rfl
  · exact swap_mult u (selectLabel 2 0 (charts x)) (selectLabel 2 0 (charts y))
  · rfl

set_option maxRecDepth 4096 in
private theorem product_bound (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) triangle).Nonempty) (i j : Fin 3) (u : ℝ) (hu : 0≤u)
    (f g : TT p → ℝ) :
    let t := graphLaw triangle hn
    let ν := t.product t
    |kernelForm ν ν (fun x y => (phi x.1 y.1-1)*(phi x.2 y.2-1)*
      mult u (selectLabel i j x) (selectLabel i j y)) f g| ≤
      3969*16*selected u (1/Real.sqrt (p:ℝ))*(1/(p:ℝ))*nrm ν f*nrm ν g := by
  let t := graphLaw triangle hn
  let ν := t.product t
  let C := selected u (1/Real.sqrt (p:ℝ))
  let S := nonemptyMasks ×ˢ nonemptyMasks
  let A (m : Mask×Mask) (x y : TT p) := monomial m.1 x.1 y.1*monomial m.2 x.2 y.2*
    mult u (selectLabel i j x) (selectLabel i j y)
  have hC : 0≤C := by unfold C selected; positivity
  have price (m : Mask×Mask) (hm : m∈S) : |kernelForm ν ν (A m) f g| ≤ 16*C*(1/(p:ℝ))*nrm ν f*nrm ν g := by
    dsimp only [S] at hm
    rw [mem_product] at hm
    have both := hm
    have l : m.1≠∅ ∧ m.1∈Layer.crossEdges.powerset := mem_erase.mp both.1
    have r : m.2≠∅ ∧ m.2∈Layer.crossEdges.powerset := mem_erase.mp both.2
    exact inserted_masks h3 hn i j _ _ (nonempty_iff_ne_empty.mpr l.1) (nonempty_iff_ne_empty.mpr r.1)
      (mem_powerset.mp l.2) (mem_powerset.mp r.2) _ hC (mult_bound w u hu) f g
  have e (x y : TT p) : (phi x.1 y.1-1)*(phi x.2 y.2-1)*mult u (selectLabel i j x) (selectLabel i j y)=
      ∑ m∈S,A m x y := by
    rw [nonempty_expand h3,nonempty_expand h3,Finset.sum_mul_sum,Finset.sum_mul,Finset.sum_product]
    apply sum_congr rfl;intro M _;rw [sum_mul]
  have linear (Z : Finset (Mask×Mask)) : kernelForm ν ν (fun x y => ∑ m∈Z,A m x y) f g =
      ∑ m∈Z,kernelForm ν ν (A m) f g := by
    induction Z using Finset.induction_on with
    | empty => simp [kernelForm,LinearMap.mk₂_apply]
    | @insert m Z h ih =>
      simp only [sum_insert h]
      rw [Layer.kernelForm_add_kernel,ih]
  dsimp only
  simp_rw [e]
  rw [linear]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum price).trans_eq
  simp only [S,sum_const,card_product,mask_count,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,C,ν,t];ring

/-- The complete `3969·16·(2uB_H+u²B_H²)q` estimate for the strictly
four-distinct double-component correction in the selected physical chart. -/
theorem score_product_bound (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) L21.cut.halfGraph).Nonempty) (j : Fin 3) (u : ℝ) (hu : 0≤u)
    (f g : Chart (ZMod p) → ℝ) :
    let μ := softLaw hn
    |kernelForm μ μ (scoreProduct u j) f g|≤
      3969*16*selected u (1/Real.sqrt (p:ℝ))*(1/(p:ℝ))*nrm μ f*nrm μ g := by
  let i := firstIndex j
  let k := secondIndex j
  let K (x y : TT p) := (phi x.1 y.1-1)*(phi x.2 y.2-1)*mult u (selectLabel i k x) (selectLabel i k y)
  have e : scoreProduct (p:=p) u j=fun x y => K (charts x) (charts y) := by
    funext x y
    unfold scoreProduct K
    rw [←chart_mult u j x y]
    simp only [mult,tiltFactor,score,selected_strict,phiEven,phiOdd]
  dsimp only
  rw [e]
  exact chart_form _ _ charts (soft_expect hn) K (product_bound h3 w (triangle_nonempty hn) i k u hu) f g

end Sarkozy.RecordInduction.MiddleRoot.Tilt.Resummed
