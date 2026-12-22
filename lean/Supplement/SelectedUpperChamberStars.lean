module

public import Supplement.SelectedUpperChamberGeometry
public import Supplement.SelectedUpperLayerTranslation
public import Sarkozy.SecondOrder.StarBudgets

/-! The explicit degrees of the two chamber neighbourhood systems give
the two-star mean and the higher-star contribution to the row deviation. -/
@[expose] public section

namespace Sarkozy.RecordInduction.UpperPrime.Chamber

open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.Spectral Sarkozy.Labellings Sarkozy.InfluenceGlue
open scoped InnerProductSpace
variable {p : ℕ} [Fact p.Prime]

def starPrice : Kind → ℕ | .el => 33 | .fl => 19
def pairPrice : Kind → ℕ | .el => 24 | .fl => 22
variable (c : Kind)
private noncomputable abbrev nb := edgeNeighbours (edge c) baseCut
private theorem neighbors : (data c).Nset = nb c := Nset_eq_edgeNeighbours _ _ (mem_edge c)

theorem Wst_price : Wst (F:=ZMod p) (data c).Nset = (starPrice c:ℝ)*rp p := by
  have hn : ∑ k, ∑ J ∈ (nb c k).powerset.filter (fun J => 3 ≤ J.card), (J.card-1)= starPrice c := by cases c <;> decide +kernel
  have hw : ∑ k, ∑ J ∈ (nb c k).powerset.filter (fun J => 3 ≤ J.card), ((J.card:ℝ)-1)= starPrice c := by
    trans ∑ k, ∑ J ∈ (nb c k).powerset.filter (fun J => 3 ≤ J.card), ((J.card-1:ℕ):ℝ)
    · apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro J hJ
      have hj := (mem_filter.mp hJ).2
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    · exact_mod_cast hn
  rw [Wst,(neighbors c),hw,ZMod.card,rp]
  ring

theorem Pst_price : Pst (F:=ZMod p) (data c).Nset = (pairPrice c:ℝ)/(p:ℝ) := by
  have hn : ∑ k, (nb c k).card.choose 2 = pairPrice c := by cases c <;> decide +kernel
  have hc : ∑ k, ((nb c k).card.choose 2:ℝ) = pairPrice c := by exact_mod_cast hn
  rw [Pst_eq_binom,(neighbors c),hc,ZMod.card]
  ring

abbrev Space (p : ℕ) := EuclideanSpace ℝ (Site → ZMod p)
noncomputable abbrev star (p : ℕ) [Fact p.Prime] := starFunction (F:=ZMod p) (data c).Nset (starCoef (p:=p) (data c))
noncomputable abbrev const (p : ℕ) [Fact p.Prime] := starConst (F:=ZMod p) (data c).Nset (starCoef (p:=p) (data c))

/-- The Euclidean deviation from the deterministic two-star term. -/
theorem row_deviation (hp2 : p ≠ 2) (hW : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) (data c).G).Nonempty) :
    ‖l2Map ((data c).halfLaw hne) ((star c) p) - ((const c) p) • cutOne (data c) hne‖ ≤ (starPrice c:ℝ)*rp p := by
  let μ := (data c).halfLaw hne
  have hvec : l2Map μ ((star c) p)-((const c) p) • cutOne (data c) hne = l2Map μ (fun x => (star c) p x-(const c) p) := by
    ext x
    simp [cutOne,l2Map_ofLp,μ]
    ring
  rw [hvec]
  apply le_of_sq_le_sq _ (by unfold rp; positivity)
  rw [norm_l2Map_sq]
  rw [←μ.expect_const (((starPrice c:ℝ)*rp p)^2)]
  unfold FiniteLaw.expect
  apply sum_le_sum
  intro x _
  by_cases h0 : μ.weight x=0
  · simp [h0]
  · apply mul_le_mul_of_nonneg_left _ (μ.nonneg x)
    have h := star_function_bounds (ringChar_zmod_ne_two hp2) hW (data c).Nset (starCoef (p:=p) (data c))
      (starCoef_abs_le (data c)) x (injective_of_halfLaw_ne_zero (data c) hne h0)
    rw [(Wst_price c)] at h
    exact sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2

theorem row_mean (hp2 : p ≠ 2) (hW : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) (data c).G).Nonempty) :
    |⟪cutOne (data c) hne,l2Map ((data c).halfLaw hne) ((star c) p)⟫_ℝ| ≤ (starPrice c:ℝ)*rp p+(pairPrice c:ℝ)/(p:ℝ) := by
  let e := cutOne (data c) hne
  let H := l2Map ((data c).halfLaw hne) ((star c) p)
  have hm : |⟪e,H-(const c) p • e⟫_ℝ| ≤ (starPrice c:ℝ)*rp p := by
    apply (abs_real_inner_le_norm _ _).trans
    rw [show ‖e‖=1 from norm_cutOne (data c) hne,one_mul]
    exact (row_deviation c) hp2 hW hne
  have h1 : ⟪e,e⟫_ℝ=1 := by rw [real_inner_self_eq_norm_sq, show ‖e‖=1 from norm_cutOne (data c) hne, one_pow]
  rw [inner_sub_right,inner_smul_right,h1,mul_one] at hm
  have hc : |(const c) p| ≤ (pairPrice c:ℝ)/(p:ℝ) := (abs_starConst_le (data c).Nset _ (starCoef_abs_le (data c))).trans_eq (Pst_price c)
  change |⟪e,H⟫_ℝ| ≤ _
  exact (abs_le.mpr ⟨by linarith [(abs_le.mp hm).1,(abs_le.mp hc).1],by linarith [(abs_le.mp hm).2,(abs_le.mp hc).2]⟩)

theorem row_mixed (hp2 : p ≠ 2) (hW : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) (data c).G).Nonempty) (v : Space p) (h0 : ⟪v,cutOne (data c) hne⟫_ℝ=0) :
    |⟪v,starOp (data c) hne (cutOne (data c) hne)⟫_ℝ| ≤ (starPrice c:ℝ)*rp p*‖v‖ := by
  let e := cutOne (data c) hne
  let H := l2Map ((data c).halfLaw hne) ((star c) p)
  have hm : |⟪v,H-(const c) p • e⟫_ℝ| ≤ ‖v‖*((starPrice c:ℝ)*rp p) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((row_deviation c) hp2 hW hne) (norm_nonneg _))
  change ⟪v,e⟫_ℝ=0 at h0
  rw [inner_sub_right,inner_smul_right,h0,mul_zero,sub_zero] at hm
  rw [stars_c (data c) hp2 hne,inner_add_right,inner_smul_right,show ⟪v,cutOne (data c) hne⟫_ℝ=0 from h0,mul_zero,add_zero]
  exact hm.trans_eq (mul_comm ..)

end Sarkozy.RecordInduction.UpperPrime.Chamber
