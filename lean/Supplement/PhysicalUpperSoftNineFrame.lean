module

public import Supplement.PhysicalUpperSoftNineStarKernel
public import Supplement.PhysicalUpperSoftNineFrameGeometry
public import Sarkozy.SpectralD.StarMatrixFeatures
public import Sarkozy.SpectralD.Features

/-! Synthesis for the physical common star dictionary. Each off-diagonal entry
uses the complete singleton or star Gram inequality in the physical graph law. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Frame
open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.Labellings
open scoped BigOperators ComplexConjugate symmDiff
variable {p : ℕ} {k : Fin 3}

noncomputable def single (p : ℕ) : ℝ :=
  let q := (p:ℝ)⁻¹
  Real.sqrt (q*(1+q)/(1-q)^2)

noncomputable def mixed (p : ℕ) (i : I) (S : Finset I) : ℝ :=
  let q := (p:ℝ)⁻¹
  let r := rp p
  let m : ℝ := S.card
  if i∈S then Real.sqrt ((q*((m-1)*r)^2+(aConst p (S.card-1)+q)^2)/(1-q)^2)
  else Real.sqrt ((r^2*(1+(m-1)*r)^2+m^2*q)/(1-q)^2)

noncomputable def joined (p : ℕ) (k : Fin 3) (S T : Finset I) : ℝ :=
  let q := (p:ℝ)⁻¹
  let D := S ∆ T
  let a := aConst p D.card+(((S ∩ T).card:ℝ)+((S.card:ℝ)-1)*((T.card:ℝ)-1))*q
  Real.sqrt ((a^2+q*(density k (pivot k D)-1))/(1-q)^2)

noncomputable def price (p : ℕ) (k : Fin 3) {D : Finset (Finset I)} : (I ⊕ D) → (I ⊕ D) → ℝ
  | .inl _, .inl _ => single p
  | .inl i, .inr S | .inr S, .inl i => mixed p i S.val
  | .inr S, .inr T => joined p k S.val T.val

theorem price_nonneg {D : Finset (Finset I)} (a b : I ⊕ D) : 0≤price p k a b := by
  cases a <;> cases b <;> dsimp only [price,single,mixed,joined]
  all_goals first | exact Real.sqrt_nonneg _ | split <;> exact Real.sqrt_nonneg _

theorem price_sym {D : Finset (Finset I)} (a b : I ⊕ D) : price p k a b=price p k b a := by
  cases a <;> cases b
  all_goals first | rfl | simp only [price,joined,symmDiff_comm,inter_comm,mul_comm]

noncomputable def Γ (p : ℕ) (k : Fin 3) (D : Finset (Finset I)) : ℝ :=
  1+(univ : Finset (I ⊕ D)).sup' ⟨.inl 0,mem_univ _⟩ (fun a => ∑ b,if a=b then 0 else price p k a b)

theorem gamma_nonneg (D : Finset (Finset I)) : 0≤Γ p k D := by
  unfold Γ
  have le := le_sup' (fun a : I ⊕ D => ∑ b,if a=b then (0:ℝ) else price p k a b) (mem_univ (.inl 0))
  have pos : 0 ≤ ∑ b : I ⊕ D,if (.inl (0:I))=b then (0:ℝ) else price p k (.inl 0) b :=
    sum_nonneg fun _ _ => by split <;> first | rfl | exact price_nonneg _ _
  linarith

variable [Fact p.Prime]
variable (hn : (injLabellings (ZMod p) (G k (Fin 1))).Nonempty)
variable (D : Finset (Finset I)) (hD : D ⊆ StarMatrix.supports I)

private theorem sizes (D : Finset (Finset I)) (hD : D ⊆ StarMatrix.supports I) (S : D) : 2≤S.val.card := (mem_filter.mp (hD S.property)).2

include hD in
private theorem mixed_bound (hp : 2^47≤p) (hp3 : p%4=3) (w : WeilBound (ZMod p))
    (i : I) (S : D) (h h' : ZMod p → ℂ) (hh' : meanC h'=0) :
    ‖∑ x,((halfLaw hn).weight x:ℂ)*(conj (kerMap (featKer D (.inl i)) h x)*kerMap (featKer D (.inr S)) h' x)‖ ≤
      mixed p i S.val * Real.sqrt (l2sq h) * Real.sqrt (l2sq h') := by
  obtain ⟨h0,h1,hi,hj⟩ := graphWeight_hyps _ (chart_nonempty hn)
  by_cases hm : i∈S.val
  · simpa only [mixed,hm,ite_true,graphWeight] using feat_vert_star_mem_entry (by omega : p≠2) hp3 w _ h0 h1 hi hj
      D i S (sizes D hD S) hm h h' hh'
  · simpa only [mixed,hm,ite_false,graphWeight] using feat_vert_star_out_entry (by omega : p≠2) hp3 w _ h0 h1 hi hj
      D i S (card_pos.mp ((by decide : 0<2).trans_le (sizes D hD S))) hm h h' hh'

include hD in
theorem entry (hp : 2^47≤p) (hp3 : p%4=3) (w : WeilBound (ZMod p)) (a b : I ⊕ D) (hab : a≠b)
    (h h' : ZMod p → ℂ) (hh : meanC h=0) (hh' : meanC h'=0) :
    ‖∑ x,((halfLaw hn).weight x:ℂ)*(conj (kerMap (featKer D a) h x)*kerMap (featKer D b) h' x)‖ ≤
      price p k a b * Real.sqrt (l2sq h) * Real.sqrt (l2sq h') := by
  obtain ⟨h0,h1,hi,hj⟩ := graphWeight_hyps _ (chart_nonempty hn)
  rcases a with i|S <;> rcases b with j|T
  · exact feat_vert_vert_entry (by omega) hp3 _ h0 h1 hi hj D (fun e => hab (congrArg Sum.inl e)) h h' hh'
  · exact mixed_bound hn D hD hp hp3 w i T h h' hh'
  · rw [←Complex.norm_conj,map_sum]
    simp only [map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
    convert mixed_bound hn D hD hp hp3 w j S h' h hh using 1
    · congr 1
      exact sum_congr rfl fun x _ => by ring
    · change mixed p j S.val*_ * _=mixed p j S.val*_ * _
      ring
  · have ne : S.val≠T.val := fun e => hab (congrArg Sum.inr (Subtype.ext e))
    have nonempty (A : D) := card_pos.mp ((by decide : 0<2).trans_le (sizes D hD A))
    exact feat_star_star_entry (by omega) hp3 w _ h0 h1 hi hj D S T (nonempty S) (nonempty T) ne
      (pivot_mem k _ (symmDiff_nonempty.mpr ne)) (pivot_density hp w hn _) h h' hh'

include hD in
theorem synthesis (hp : 2^47≤p) (hp3 : p%4=3) (w : WeilBound (ZMod p)) :
    Synthesis (halfLaw hn) D (Γ p k D) := by
  intro h hh
  simp only [StarMatrix.featKer_eq_features]
  obtain ⟨h0,h1,hi,hj⟩ := graphWeight_hyps _ (chart_nonempty hn)
  apply synthesis_bound _ (featKer D) (price p k) (price_nonneg) (price_sym)
    (fun a => le_sup' (fun i : I ⊕ D => ∑ j,if i=j then 0 else price p k i j) (mem_univ a)) _ _ h hh
  · exact feat_diag (by omega) hp3 _ h0 h1 hi hj D
      (fun S hS => card_pos.mp ((by decide : 0<2).trans_le (sizes D hD ⟨S,hS⟩)))
  · exact entry hn D hD hp hp3 w

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Frame
