module

public import Supplement.SelectedUpperRootHighLower
public import Supplement.SelectedUpperRootPivotPhysical

/-! The high-prime positive envelopes. On the invariant centered space the
star form vanishes, and on the constant direction the mixed star form is
controlled by the signed pivot norm. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame

open Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.Spectral Sarkozy.Labellings Sarkozy.InfluenceGlue
open scoped InnerProductSpace

def mixedPrice : Cut → ℕ | .chamber => 421 | .layer => 205
def upperPrice : Cut → ℕ | .chamber => 178000 | .layer => 42500

variable (c : Cut) {p : ℕ} [Fact p.Prime] (hp : lowerAnchor c ≤ p) (hp3 : p%4=3)
  (W : Target.Weil) (M : Target.MovingRoot) (F : Target.FourCycle)
  (hne : (injLabellings (ZMod p) (physical c).G).Nonempty)

include hp hp3 W M F in
theorem sharp_mixed (v : Space c p) (hv : ⟪v,cutOne (physical c) hne⟫_ℝ=0) :
    |⟪v,cutOp (physical c) hne (cutOne (physical c) hne)⟫_ℝ| ≤ ((mixedPrice c:ℝ)*rp p)*‖v‖ := by
  let D := physical c
  let e := cutOne D hne
  let H := l2Map (D.halfLaw hne) (star c p)
  have h64 := (anchor64 c).trans hp
  have hw := weilBound_of_target W p (by omega)
  have h4 := DLK.fourCycleBound (p:=p) F (by omega)
  have hZ := high_normalizer c hp hw h4 hne
  have hZi := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<999/1000) hZ
  rw [one_div,one_div] at hZi
  have hS := centered_star c hp hp3 W M hne
  change ‖H-⟪e,H⟫_ℝ • e‖ ≤ _ at hS
  have hs : |⟪v,starOp (physical c) hne e⟫_ℝ| ≤ (rp p*(marginalPrice c:ℝ))*‖v‖ := by
    rw [stars_c (physical c) (by omega) hne,inner_add_right,inner_smul_right,hv,mul_zero,add_zero]
    have hc := abs_real_inner_le_norm v (H-⟪e,H⟫_ℝ • e)
    rw [inner_sub_right,inner_smul_right,show ⟪v,e⟫_ℝ=0 from hv,mul_zero,sub_zero] at hc
    exact hc.trans ((mul_le_mul_of_nonneg_left hS (norm_nonneg v)).trans_eq (mul_comm ..))
  have he := residual c hp hw h4 hne v e
  rw [show ‖e‖=1 from norm_cutOne D hne,mul_one] at he
  rw [Cx.cutOp_eq_K0 (physical c) hne,inner_smul_right,abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ Cx.Z0 (physical c) hne)),
    Cx.K0_expansion (physical c) hne (by omega),inner_sub_right,inner_add_right,inner_add_right,
    inner_smul_right,hv,mul_zero,zero_add,add_sub_assoc,←inner_sub_right]
  have herr := (abs_add_le _ _).trans (add_le_add hs he)
  apply (mul_le_mul hZi herr (abs_nonneg _) (by norm_num)).trans
  have hprice : (999/1000:ℝ)⁻¹*((marginalPrice c:ℝ)+(residualPrice c:ℝ)) ≤ mixedPrice c := by
    cases c <;> norm_num [marginalPrice,residualPrice,mixedPrice]
  have hr : 0 ≤ rp p := by unfold rp; positivity
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprice hr) (norm_nonneg v)]

include hp hp3 W M F in
theorem high_upper (v : Space c p) :
    ⟪v,cutOp (physical c) hne v⟫_ℝ ≤ (1+(upperPrice c:ℝ)/p)*‖v‖^2 := by
  have h64 := (anchor64 c).trans hp
  have hw := weilBound_of_target W p (by omega)
  have h4 := DLK.fourCycleBound (p:=p) F (by omega)
  have hZ := high_normalizer c hp hw h4 hne
  have hr : 0 ≤ rp p := by unfold rp; positivity
  have h := Layer.upper (physical c) hne (δ:=(mixedPrice c:ℝ)*rp p) (ε:=1/1000) (by norm_num)
    (sharp_mixed c hp hp3 W M F hne) (fun u huI hu => by
      rw [Cx.cutOp_eq_K0 (physical c) hne,inner_smul_right,←div_eq_inv_mul,
        div_le_iff₀ (by linarith : 0 < Cx.Z0 (physical c) hne),Cx.K0_expansion (physical c) hne (by omega),
        hu,zero_smul,zero_add,inner_sub_right,inner_add_right,Layer.star_centered (physical c) hne u huI hu,
        zero_add,←inner_sub_right]
      have he := (abs_le.mp (residual c hp hw h4 hne u u)).2
      rw [←sq] at he
      apply he.trans
      have htest : (residualPrice c:ℝ)*(lowerScale c:ℝ)⁻¹ ≤ (1/1000)*(999/1000) := by
        cases c <;> norm_num [residualPrice,lowerScale]
      have he' := (mul_le_mul_of_nonneg_left (high_rate c hp) (Nat.cast_nonneg (residualPrice c))).trans
        (htest.trans (mul_le_mul_of_nonneg_left hZ (by norm_num)))
      nlinarith only [mul_le_mul_of_nonneg_right he' (sq_nonneg ‖u‖)]) v
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply add_le_add_right
  rw [mul_pow,rp_sq,div_eq_mul_inv (upperPrice c:ℝ)]
  have htest : (mixedPrice c:ℝ)^2/(1-1/1000) ≤ upperPrice c := by
    cases c <;> norm_num [mixedPrice,upperPrice]
  calc _ = ((mixedPrice c:ℝ)^2/(1-1/1000))*(p:ℝ)⁻¹ := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right htest (by positivity)

end Sarkozy.RecordInduction.UpperPrime.RootFrame
