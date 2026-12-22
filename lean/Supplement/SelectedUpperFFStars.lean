module

public import Supplement.SelectedUpperFFGeometry
public import Supplement.SelectedUpperLayerTranslation
public import Sarkozy.SecondOrder.StarBudgets

/-! The two cubic FF22 rows contribute at most 4/√p to the fluctuation
of the star function. The twelve quadratic stars contribute constants. -/
@[expose] public section

namespace Sarkozy.RecordInduction.UpperPrime.FF

open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.Spectral Sarkozy.Labellings Sarkozy.InfluenceGlue
open scoped InnerProductSpace
variable {p : ℕ} [Fact p.Prime]

private noncomputable abbrev nb := edgeNeighbours (twoLayerEdge typeF typeF) D.cut
private theorem neighbors : D.Nset = nb := Nset_eq_edgeNeighbours D _ (fun u v =>
  mem_twoLayerGraph _ _ PartV.FType.F.rel_proper PartV.FType.F.rel_proper (u,v))

theorem Wst_price : Wst (F:=ZMod p) D.Nset = 4*rp p := by
  have hn : ∑ k, ∑ J ∈ (nb k).powerset.filter (fun J => 3 ≤ J.card), (J.card-1)=4 := by decide +kernel
  have hw : ∑ k, ∑ J ∈ (nb k).powerset.filter (fun J => 3 ≤ J.card), ((J.card:ℝ)-1)=4 := by
    trans ∑ k, ∑ J ∈ (nb k).powerset.filter (fun J => 3 ≤ J.card), ((J.card-1:ℕ):ℝ)
    · apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro J hJ
      have hj := (mem_filter.mp hJ).2
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    · exact_mod_cast hn
  rw [Wst,neighbors,hw,ZMod.card,rp]
  ring

theorem Pst_price : Pst (F:=ZMod p) D.Nset = 12/(p:ℝ) := by
  have hn : ∑ k, (nb k).card.choose 2 = 12 := by decide +kernel
  have hc : ∑ k, ((nb k).card.choose 2:ℝ) = 12 := by exact_mod_cast hn
  rw [Pst_eq_binom,neighbors,hc,ZMod.card]
  ring

abbrev Space (p : ℕ) := EuclideanSpace ℝ (D.cut.Half → ZMod p)
noncomputable abbrev star (p : ℕ) [Fact p.Prime] := starFunction (F:=ZMod p) D.Nset (starCoef (p:=p) D)
noncomputable abbrev const (p : ℕ) [Fact p.Prime] := starConst (F:=ZMod p) D.Nset (starCoef (p:=p) D)

/-- The Euclidean deviation from the deterministic two-star term. -/
theorem row_deviation (hp2 : p ≠ 2) (hW : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) D.G).Nonempty) :
    ‖l2Map (D.halfLaw hne) (star p) - (const p) • cutOne D hne‖ ≤ 4*rp p := by
  let μ := D.halfLaw hne
  have hvec : l2Map μ (star p)-(const p) • cutOne D hne = l2Map μ (fun x => star p x-const p) := by
    ext x
    simp [cutOne,l2Map_ofLp,μ]
    ring
  rw [hvec]
  apply le_of_sq_le_sq _ (by unfold rp; positivity)
  rw [norm_l2Map_sq]
  rw [←μ.expect_const ((4*rp p)^2)]
  unfold FiniteLaw.expect
  apply sum_le_sum
  intro x _
  by_cases h0 : μ.weight x=0
  · simp [h0]
  · apply mul_le_mul_of_nonneg_left _ (μ.nonneg x)
    have h := star_function_bounds (ringChar_zmod_ne_two hp2) hW D.Nset (starCoef (p:=p) D)
      (starCoef_abs_le D) x (injective_of_halfLaw_ne_zero D hne h0)
    rw [Wst_price] at h
    exact sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2

theorem row_mean (hp2 : p ≠ 2) (hW : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) D.G).Nonempty) :
    |⟪cutOne D hne,l2Map (D.halfLaw hne) (star p)⟫_ℝ| ≤ 4*rp p+12/(p:ℝ) := by
  let e := cutOne D hne
  let H := l2Map (D.halfLaw hne) (star p)
  have hm : |⟪e,H-const p • e⟫_ℝ| ≤ 4*rp p := by
    apply (abs_real_inner_le_norm _ _).trans
    rw [show ‖e‖=1 from norm_cutOne D hne,one_mul]
    exact row_deviation hp2 hW hne
  have h1 : ⟪e,e⟫_ℝ=1 := by rw [real_inner_self_eq_norm_sq, show ‖e‖=1 from norm_cutOne D hne, one_pow]
  rw [inner_sub_right,inner_smul_right,h1,mul_one] at hm
  have hc : |const p| ≤ 12/(p:ℝ) := (abs_starConst_le D.Nset _ (starCoef_abs_le D)).trans_eq Pst_price
  change |⟪e,H⟫_ℝ| ≤ _
  exact (abs_le.mpr ⟨by linarith [(abs_le.mp hm).1,(abs_le.mp hc).1],by linarith [(abs_le.mp hm).2,(abs_le.mp hc).2]⟩)

theorem row_mixed (hp2 : p ≠ 2) (hW : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) D.G).Nonempty) (v : Space p) (h0 : ⟪v,cutOne D hne⟫_ℝ=0) :
    |⟪v,starOp D hne (cutOne D hne)⟫_ℝ| ≤ 4*rp p*‖v‖ := by
  let e := cutOne D hne
  let H := l2Map (D.halfLaw hne) (star p)
  have hm : |⟪v,H-const p • e⟫_ℝ| ≤ ‖v‖*(4*rp p) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (row_deviation hp2 hW hne) (norm_nonneg _))
  change ⟪v,e⟫_ℝ=0 at h0
  rw [inner_sub_right,inner_smul_right,h0,mul_zero,sub_zero] at hm
  rw [stars_c D hp2 hne,inner_add_right,inner_smul_right,show ⟪v,cutOne D hne⟫_ℝ=0 from h0,mul_zero,add_zero]
  exact hm.trans_eq (mul_comm ..)

end Sarkozy.RecordInduction.UpperPrime.FF
