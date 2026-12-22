module

public import Supplement.SelectedUpperELStars
public import Supplement.SelectedUpperELNonstar
public import Supplement.SelectedUpperELCollisionCount
public import Supplement.SelectedUpperFLPositive
public import Supplement.SelectedOrbitOperators
public import Sarkozy.DLK.Basic

/-! Positive EL22 envelope at both selected anchors. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.EL

open Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.Spectral Sarkozy.Labellings Sarkozy.InfluenceGlue Sarkozy.Extraction
open scoped InnerProductSpace
variable {p : ℕ} [Fact p.Prime] (hp : 2^46 ≤ p) (hW : WeilBound (ZMod p))
  (hne : (injLabellings (ZMod p) D.G).Nonempty)
  (err : ∀ v u : Space p, |⟪v,Cx.nsOp D hne u-Cx.collOp D hne u⟫_ℝ| ≤ (150014000/(p:ℝ))*(‖v‖*‖u‖))

include hp hW err in
theorem normalizer : (9999/10000:ℝ) ≤ Cx.Z0 D hne := by
  let e := cutOne D hne
  have hu : ‖e‖=1 := norm_cutOne D hne
  have hh : ⟪e,e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,hu,one_pow]
  have h := Cx.inner_K0_one D hne
  rw [Cx.K0_expansion D hne (by omega),stars_c D (by omega) hne] at h
  change ⟪e, ⟪e,e⟫_ℝ • e + (l2Map (D.halfLaw hne) (star p) + _ • e) + _ - _⟫_ℝ = _ at h
  rw [hh,one_smul,inner_sub_right,inner_add_right,inner_add_right,inner_add_right,inner_smul_right,hh,mul_one] at h
  have he := err e e
  rw [inner_sub_right,hu,mul_one,mul_one] at he
  have hs := row_mean hW hne
  change |⟪e,l2Map (D.halfLaw hne) (star p)⟫_ℝ| ≤ _ at hs
  have hpR : (70368744177664:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 < (p:ℝ) := by linarith
  have hfee : 2*(126/(p:ℝ))+150014000/p ≤ 3/1000000 := by
    rw [show 2*(126/(p:ℝ))+150014000/p=150014252/p by ring,div_le_iff₀ hp0]
    linarith
  have hr : rp p ≤ 1/8388608 := FE.rate hp
  linarith only [h,(abs_le.mp hs).1,(abs_le.mp he).1,hr,hfee]

include hp hW err in
theorem mixed (v : Space p) (hv : ⟪v,cutOne D hne⟫_ℝ=0) :
    |⟪v,cutOp D hne (cutOne D hne)⟫_ℝ| ≤
      ((180*rp p+150014126/(p:ℝ))/(9999/10000))*‖v‖ := by
  let e := cutOne D hne
  have hZ := normalizer hp hW hne err
  have hZi := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<9999/10000) hZ
  rw [one_div,one_div] at hZi
  have hs := row_mixed (by omega) hW hne v hv
  have he := err v e
  rw [show ‖e‖=1 from norm_cutOne D hne,mul_one] at he
  rw [Cx.cutOp_eq_K0 D hne,inner_smul_right,abs_mul,abs_of_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ Cx.Z0 D hne)),
    Cx.K0_expansion D hne (by omega),inner_sub_right,inner_add_right,inner_add_right,inner_smul_right,hv,
    mul_zero,zero_add,add_sub_assoc,←inner_sub_right]
  have herr := (abs_add_le _ _).trans (add_le_add hs he)
  apply (mul_le_mul hZi herr (abs_nonneg _) (by norm_num)).trans_eq
  ring

include hp hW err in
private theorem centered (v : Space p) (hI : Layer.Invariant D v) (hv : ⟪cutOne D hne,v⟫_ℝ=0) :
    ⟪v,cutOp D hne v⟫_ℝ ≤ (1/1000)*‖v‖^2 := by
  have hZ := normalizer hp hW hne err
  rw [Cx.cutOp_eq_K0 D hne,inner_smul_right,←div_eq_inv_mul,div_le_iff₀ (by linarith),
    Cx.K0_expansion D hne (by omega),hv,zero_smul,zero_add,
    inner_sub_right,inner_add_right,Layer.star_centered D hne v hI hv,zero_add,←inner_sub_right]
  have he := (le_abs_self _).trans (err v v)
  rw [←sq] at he
  have hpR : (70368744177664:ℝ) ≤ p := by exact_mod_cast hp
  have hfee : 150014000/(p:ℝ) ≤ (1/1000)*(9999/10000) := by
    rw [div_le_iff₀ (by linarith : 0 < (p:ℝ))]; linarith
  have hsc := hfee.trans (mul_le_mul_of_nonneg_left hZ (by norm_num : 0 ≤ (1/1000:ℝ)))
  exact he.trans ((mul_le_mul_of_nonneg_right hsc (sq_nonneg _)).trans_eq (by ring))

include hW err in
/-- At every selected upper prime EL22 satisfies the single envelope 1+38000/p. -/
theorem positive_of_error (h47 : 2^47 ≤ p) (v : Space p) :
    ⟪v,cutOp D hne v⟫_ℝ ≤ (1+(38000)/(p:ℝ))*‖v‖^2 := by
  have h46 : 2^46 ≤ p := by omega
  apply (Layer.upper D hne (by norm_num) (mixed h46 hW hne err) (centered h46 hW hne err) v).trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply add_le_add_right
  have hpR : (11800000:ℝ)^2 ≤ p := by
    exact_mod_cast (show 11800000^2 ≤ 2^47 by decide +kernel).trans h47
  have hr : rp p ≤ 1/11800000 := by
    simpa only [rp,one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<11800000)
      ((Real.le_sqrt (by norm_num) (by positivity)).mpr hpR)
  have hr0 : 0 ≤ rp p := by unfold rp; positivity
  rw [div_eq_mul_inv (150014126:ℝ),div_eq_mul_inv (38000:ℝ),←rp_sq]
  have hm : 0 ≤ 180+150014126*rp p := by positivity
  have he := pow_le_pow_left₀ hm (by linarith : 180+150014126*rp p ≤ 180+150014126*(1/11800000:ℝ)) 2
  calc _ = (((180+150014126*rp p)^2)/(9999/10000)^2/(1-1/1000))*(rp p)^2 := by ring
       _ ≤ _ := by
         apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
         norm_num at he ⊢
         linarith

include hW in
theorem err_form (h4 : FourCycleBound p) (v u : Space p) (hp : 2^46 ≤ p) :
    |⟪v,Cx.nsOp D hne u-Cx.collOp D hne u⟫_ℝ| ≤ (150014000/(p:ℝ))*(‖v‖*‖u‖) := by
  have he := (norm_sub_le _ _).trans (add_le_add (nonstar_count hp hW h4 hne u) (collision_count hp hW hne u))
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans_eq (by ring))

theorem selected_positive (w : Target.Weil) (f : Target.FourCycle) (h : PartV.P3 ≤ p)
    (hne : (injLabellings (ZMod p) D.G).Nonempty) (v : Space p) :
    ⟪v,cutOp D hne v⟫_ℝ ≤ (1+((commonParams (decide (2^48 ≤ p)) .el).B:ℝ)/p)*‖v‖^2 := by
  have h47 : 2^47 ≤ p := (show 2^47 ≤ PartV.P3 by decide +kernel).trans h
  have hW := weilBound_of_target w p (by omega)
  have h4 := DLK.fourCycleBound f (p:=p) (by omega)
  apply (positive_of_error hW hne (fun v u => err_form hW hne h4 v u (by omega)) h47 v).trans
  have hB : ∀ b : Bool, (38000:ℚ) ≤ (commonParams b .el).B := by decide +kernel
  have hBR := (Rat.cast_le (K:=ℝ)).mpr (hB (decide (2^48 ≤ p)))
  push_cast at hBR
  exact mul_le_mul_of_nonneg_right (add_le_add_right (div_le_div_of_nonneg_right hBR (Nat.cast_nonneg p)) _) (sq_nonneg _)

end Sarkozy.RecordInduction.UpperPrime.EL

namespace Sarkozy.RecordInduction.UpperPrime

open Sarkozy.Labellings Sarkozy.PartV
open scoped InnerProductSpace

/-- The EL22 and FL22 common cuts each need only their lower Rayleigh estimate. -/
def RemainingCommonPrimeEstimate (p : ℕ) [Fact p.Prime] (high : Bool) : CommonCut → Prop
  | .el => ∀ (hne : (injLabellings (ZMod p) EL.D.G).Nonempty) (v : EL.Space p),
      -(((commonParams high .el).g:ℝ)*(Real.sqrt p)⁻¹)*‖v‖^2 ≤ ⟪v,Spectral.cutOp EL.D hne v⟫_ℝ
  | .fl => ∀ (hne : (injLabellings (ZMod p) FL.D.G).Nonempty) (v : FL.Space p),
      -(((commonParams high .fl).g:ℝ)*(Real.sqrt p)⁻¹)*‖v‖^2 ≤ ⟪v,Spectral.cutOp FL.D hne v⟫_ℝ
  | c => CommonPrimeEstimate p high c

theorem common_of_remaining {p : ℕ} [Fact p.Prime] (w : Target.Weil) (f : Target.FourCycle)
    (hp : P3 ≤ p) (c : CommonCut) (h : RemainingCommonPrimeEstimate p (decide (2^48 ≤ p)) c) :
    CommonPrimeEstimate p (decide (2^48 ≤ p)) c := by
  cases c with
  | el => exact fun hne v => ⟨h hne v,EL.selected_positive w f hp hne v⟩
  | fl => exact fun hne v => ⟨h hne v,FL.selected_positive w f hp hne v⟩
  | _ => exact h

end Sarkozy.RecordInduction.UpperPrime
