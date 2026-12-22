module

public import Supplement.SelectedUpperDoubleChamberGeometry
public import Supplement.SelectedUpperLayerTranslation
public import Sarkozy.PositiveRoots.CoherentGradedMeans
public import Sarkozy.SecondOrder.StarBudgets

/-! The even-degree Weil bound (prices c) every physical (star c) of the two
large chamber cuts at both published nonroot anchors. -/
@[expose] public section

namespace Sarkozy.RecordInduction.UpperPrime.DoubleChamber

open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.Spectral Sarkozy.Labellings Sarkozy.InfluenceGlue
open Sarkozy.PositiveRoots.CoherentFrame
open scoped InnerProductSpace

variable (c : Kind) {p : ℕ} [Fact p.Prime]
abbrev Space (p : ℕ) := EuclideanSpace ℝ (Site → ZMod p)
noncomputable abbrev star (p : ℕ) [Fact p.Prime] := starFunction (F:=ZMod p) (data c).Nset (starCoef (p:=p) (data c))

def lead : Kind → ℕ | .el => 3972 | .fl => 2148
def corr : Kind → ℕ | .el => 846 | .fl => 558
private def leading (s : Finset Site) : ℕ := s.card - 1 - (if s.card%2=0 then 1 else 0)
private def correction (s : Finset Site) : ℕ := if s.card%2=0 then 1 else 0

private theorem prices : (∑ k, ∑ J ∈ ((data c).Nset k).powerset.filter (fun J => J.Nonempty), leading J)  = lead c ∧
    (∑ k, ∑ J ∈ ((data c).Nset k).powerset.filter (fun J => J.Nonempty), correction J)  = corr c := by
  rw [Nset_eq_edgeNeighbours (data c) (edge c) (mem_edge c)]
  cases c <;> decide +kernel

private theorem pointwise (hW : WeilBound (ZMod p)) (x : Site → ZMod p) (hx : Function.Injective x) :
    |(star c) p x| ≤ (lead c:ℝ)*rp p + (corr c:ℝ)/(p:ℝ) := by
  have hr : 0 ≤ rp p := by unfold rp; positivity
  let sets := fun k : Site => ((data c).Nset k).powerset.filter (fun J => J.Nonempty)
  have hterm (k : Site) (J : Finset Site) (hJ : J ∈ sets k) :
      |starCoef (p:=p) (data c) k J * starTrace (J.image x)| ≤ (leading J:ℝ)*rp p+(correction J:ℝ)*(p:ℝ)⁻¹ := by
    obtain ⟨hm,hn⟩ := mem_filter.mp hJ
    have hj := (card_le_card (mem_powerset.mp hm)).trans ((cross_degree c) k)
    have hj0 := card_pos.mpr hn
    have he := abs_starMean_graded hW hn x hx.injOn
    rw [starMean_eq_starTrace J x hx.injOn] at he
    rw [abs_mul]
    apply (mul_le_mul (starCoef_abs_le (data c) k J) he (abs_nonneg _) (by norm_num)).trans
    rw [one_mul]
    interval_cases h : J.card <;> norm_num [leading,correction,h,gradedStarPrice]
  unfold star starFunction
  apply (abs_sum_le_sum_abs _ _).trans
  calc _ ≤ ∑ k, ∑ J ∈ sets k, ((leading J:ℝ)*rp p+(correction J:ℝ)*(p:ℝ)⁻¹) :=
          sum_le_sum fun k _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun J h => hterm k J h)
       _ = (∑ k, ∑ J ∈ sets k, (leading J:ℝ))*rp p + (∑ k, ∑ J ∈ sets k, (correction J:ℝ))*(p:ℝ)⁻¹ := by
          simp only [sum_add_distrib, sum_mul]
       _ = _ := by
          have hL : (∑ k, ∑ J ∈ sets k, (leading J:ℝ))  = lead c := by exact_mod_cast (prices c).1
          have hQ : (∑ k, ∑ J ∈ sets k, (correction J:ℝ))  = corr c := by exact_mod_cast (prices c).2
          rw [hL,hQ,div_eq_mul_inv]

theorem row_norm (hW : WeilBound (ZMod p)) (hne : (injLabellings (ZMod p) (data c).G).Nonempty) :
    ‖l2Map ((data c).halfLaw hne) ((star c) p)‖ ≤ (lead c:ℝ)*rp p+(corr c:ℝ)/(p:ℝ) := by
  let μ := (data c).halfLaw hne
  apply le_of_sq_le_sq _ (by unfold rp; positivity)
  rw [norm_l2Map_sq,←μ.expect_const (((lead c:ℝ)*rp p+(corr c:ℝ)/(p:ℝ))^2)]
  unfold FiniteLaw.expect
  apply sum_le_sum
  intro x _
  by_cases h0 : μ.weight x=0
  · change μ.weight x * _ ≤ μ.weight x * _
    simp [h0]
  · apply mul_le_mul_of_nonneg_left _ (μ.nonneg x)
    have h := (pointwise c) hW x (injective_of_halfLaw_ne_zero (data c) hne h0)
    exact sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2

theorem row_mean (hW : WeilBound (ZMod p)) (hne : (injLabellings (ZMod p) (data c).G).Nonempty) :
    |⟪cutOne (data c) hne,l2Map ((data c).halfLaw hne) ((star c) p)⟫_ℝ| ≤ (lead c:ℝ)*rp p+(corr c:ℝ)/(p:ℝ) := by
  apply (abs_real_inner_le_norm _ _).trans
  rw [norm_cutOne (data c) hne,one_mul]
  exact (row_norm c) hW hne

theorem row_mixed (hp2 : p ≠ 2) (hW : WeilBound (ZMod p)) (hne : (injLabellings (ZMod p) (data c).G).Nonempty)
    (v : Space p) (hv : ⟪v,cutOne (data c) hne⟫_ℝ=0) :
    |⟪v,starOp (data c) hne (cutOne (data c) hne)⟫_ℝ| ≤ ((lead c:ℝ)*rp p+(corr c:ℝ)/(p:ℝ))*‖v‖ := by
  rw [stars_c (data c) hp2 hne,inner_add_right,inner_smul_right,hv,mul_zero,add_zero]
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left ((row_norm c) hW hne) (norm_nonneg _)).trans_eq (mul_comm ..))

end Sarkozy.RecordInduction.UpperPrime.DoubleChamber
