module

public import Supplement.SelectedUpperELGeometry
public import Supplement.SelectedUpperLayerTranslation
public import Sarkozy.PositiveRoots.CoherentGradedMeans
public import Sarkozy.SecondOrder.StarBudgets

/-! The quartic Weil improvement in the EL22 row. Each site has four
neighbours and contributes four cubic traces and one quartic trace. -/
@[expose] public section

namespace Sarkozy.RecordInduction.UpperPrime.EL

open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.Spectral Sarkozy.Labellings Sarkozy.InfluenceGlue
open Sarkozy.PositiveRoots.CoherentFrame
open scoped InnerProductSpace

variable {p : ℕ} [Fact p.Prime]
abbrev Space (p : ℕ) := EuclideanSpace ℝ (Site → ZMod p)
noncomputable abbrev star (p : ℕ) [Fact p.Prime] := starFunction (F:=ZMod p) D.Nset (starCoef (p:=p) D)

private def leading (s : Finset Site) : ℕ := if 3 ≤ s.card then 2 else 0
private def correction (s : Finset Site) : ℕ := if s.card=2 ∨ s.card=4 then 1 else 0

private theorem prices : (∑ k, ∑ J ∈ (D.Nset k).powerset.filter (fun J => J.Nonempty), leading J) = 180 ∧
    (∑ k, ∑ J ∈ (D.Nset k).powerset.filter (fun J => J.Nonempty), correction J) = 126 := by
  rw [Nset_eq_edgeNeighbours D (twoLayerEdge typeE typeL) mem_edge]
  decide +kernel

private theorem pointwise (hW : WeilBound (ZMod p)) (x : Site → ZMod p) (hx : Function.Injective x) :
    |star p x| ≤ 180*rp p + 126/(p:ℝ) := by
  have hr : 0 ≤ rp p := by unfold rp; positivity
  let sets := fun k : Site => (D.Nset k).powerset.filter (fun J => J.Nonempty)
  have hterm (k : Site) (J : Finset Site) (hJ : J ∈ sets k) :
      |starCoef (p:=p) D k J * starTrace (J.image x)| ≤ (leading J:ℝ)*rp p+(correction J:ℝ)*(p:ℝ)⁻¹ := by
    obtain ⟨hm,hn⟩ := mem_filter.mp hJ
    have hj := (card_le_card (mem_powerset.mp hm)).trans (cross_degree k)
    have hj0 := card_pos.mpr hn
    have he := abs_starMean_graded hW hn x hx.injOn
    rw [starMean_eq_starTrace J x hx.injOn] at he
    rw [abs_mul]
    apply (mul_le_mul (starCoef_abs_le D k J) he (abs_nonneg _) (by norm_num)).trans
    rw [one_mul]
    interval_cases h : J.card <;> norm_num [leading,correction,h,gradedStarPrice_one,
      gradedStarPrice_two,gradedStarPrice_three,gradedStarPrice_four]
  unfold star starFunction
  apply (abs_sum_le_sum_abs _ _).trans
  calc _ ≤ ∑ k, ∑ J ∈ sets k, ((leading J:ℝ)*rp p+(correction J:ℝ)*(p:ℝ)⁻¹) :=
          sum_le_sum fun k _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun J h => hterm k J h)
       _ = (∑ k, ∑ J ∈ sets k, (leading J:ℝ))*rp p + (∑ k, ∑ J ∈ sets k, (correction J:ℝ))*(p:ℝ)⁻¹ := by
          simp only [sum_add_distrib, sum_mul]
       _ = _ := by
          have hL : (∑ k, ∑ J ∈ sets k, (leading J:ℝ)) = 180 := by exact_mod_cast prices.1
          have hQ : (∑ k, ∑ J ∈ sets k, (correction J:ℝ)) = 126 := by exact_mod_cast prices.2
          rw [hL,hQ,div_eq_mul_inv]

theorem row_norm (hW : WeilBound (ZMod p)) (hne : (injLabellings (ZMod p) D.G).Nonempty) :
    ‖l2Map (D.halfLaw hne) (star p)‖ ≤ 180*rp p+126/(p:ℝ) := by
  let μ := D.halfLaw hne
  apply le_of_sq_le_sq _ (by unfold rp; positivity)
  rw [norm_l2Map_sq,←μ.expect_const ((180*rp p+126/(p:ℝ))^2)]
  unfold FiniteLaw.expect
  apply sum_le_sum
  intro x _
  by_cases h0 : μ.weight x=0
  · change μ.weight x * _ ≤ μ.weight x * _
    simp [h0]
  · apply mul_le_mul_of_nonneg_left _ (μ.nonneg x)
    have h := pointwise hW x (injective_of_halfLaw_ne_zero D hne h0)
    exact sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2

theorem row_mean (hW : WeilBound (ZMod p)) (hne : (injLabellings (ZMod p) D.G).Nonempty) :
    |⟪cutOne D hne,l2Map (D.halfLaw hne) (star p)⟫_ℝ| ≤ 180*rp p+126/(p:ℝ) := by
  apply (abs_real_inner_le_norm _ _).trans
  rw [norm_cutOne D hne,one_mul]
  exact row_norm hW hne

theorem row_mixed (hp2 : p ≠ 2) (hW : WeilBound (ZMod p)) (hne : (injLabellings (ZMod p) D.G).Nonempty)
    (v : Space p) (hv : ⟪v,cutOne D hne⟫_ℝ=0) :
    |⟪v,starOp D hne (cutOne D hne)⟫_ℝ| ≤ (180*rp p+126/(p:ℝ))*‖v‖ := by
  rw [stars_c D hp2 hne,inner_add_right,inner_smul_right,hv,mul_zero,add_zero]
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (row_norm hW hne) (norm_nonneg _)).trans_eq (mul_comm ..))

end Sarkozy.RecordInduction.UpperPrime.EL
