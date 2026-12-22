module

public import Supplement.SelectedUpperDoubleChamberStars
public import Supplement.SelectedUpperDoubleChamberNonstar
public import Supplement.SelectedUpperDoubleChamberCollisionCount
public import Supplement.SelectedOrbitOperators
public import Supplement.SelectedUpperChamberVerified
public import Sarkozy.DLK.Basic

/-! The larger EL21 and FL21 chamber cuts satisfy both published positive envelopes. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.DoubleChamber

open Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.Spectral Sarkozy.Labellings Sarkozy.InfluenceGlue Sarkozy.Extraction
open scoped InnerProductSpace
def upperBudget : Kind → ℕ | .el => 20000000 | .fl => 6120000

variable (c : Kind) {p : ℕ} [Fact p.Prime] (hp : 2^47 ≤ p) (hW : WeilBound (ZMod p))
  (hne : (injLabellings (ZMod p) (data c).G).Nonempty)
  (err : ∀ v u : Space p, |⟪v,Cx.nsOp (data c) hne u-Cx.collOp (data c) hne u⟫_ℝ| ≤ (3690150000/(p:ℝ))*(‖v‖*‖u‖))

include hp hW err in
theorem normalizer : (999/1000:ℝ) ≤ Cx.Z0 (data c) hne := by
  let e := cutOne (data c) hne
  have hu : ‖e‖=1 := norm_cutOne (data c) hne
  have hh : ⟪e,e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,hu,one_pow]
  have h := Cx.inner_K0_one (data c) hne
  rw [Cx.K0_expansion (data c) hne (by omega),stars_c (data c) (by omega) hne] at h
  change ⟪e, ⟪e,e⟫_ℝ • e + (l2Map ((data c).halfLaw hne) (star c p) + _ • e) + _ - _⟫_ℝ = _ at h
  rw [hh,one_smul,inner_sub_right,inner_add_right,inner_add_right,inner_add_right,inner_smul_right,hh,mul_one] at h
  have he := err e e
  rw [inner_sub_right,hu,mul_one,mul_one] at he
  have hs := row_mean c hW hne
  change |⟪e,l2Map ((data c).halfLaw hne) (star c p)⟫_ℝ| ≤ _ at hs
  have hpR : (140737488355328:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 < (p:ℝ) := by linarith
  have hw : (lead c:ℝ) ≤ 3972 := by cases c <;> norm_num [lead]
  have hc : (corr c:ℝ) ≤ 846 := by cases c <;> norm_num [corr]
  have hq := div_le_div_of_nonneg_right hc hp0.le
  have hr : rp p ≤ 1/11800000 := by
    simpa only [rp,one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<11800000)
      ((Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith : (11800000:ℝ)^2 ≤ p))
  have hs' := mul_le_mul hw hr (by unfold rp; positivity) (by norm_num)
  have hfee : 2*(846/(p:ℝ))+3690150000/p ≤ 3/100000 := by
    rw [show 2*(846/(p:ℝ))+3690150000/p=3690151692/p by ring,div_le_iff₀ hp0]
    linarith
  linarith only [h,(abs_le.mp hs).1,(abs_le.mp he).1,hq,hs',hfee]

include hp hW err in
theorem mixed (v : Space p) (hv : ⟪v,cutOne (data c) hne⟫_ℝ=0) :
    |⟪v,cutOp (data c) hne (cutOne (data c) hne)⟫_ℝ| ≤
      (((lead c:ℝ)*rp p+(3690150000+(corr c:ℝ))/(p:ℝ))/(999/1000))*‖v‖ := by
  let e := cutOne (data c) hne
  have hZ := normalizer c hp hW hne err
  have hZi := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<999/1000) hZ
  rw [one_div,one_div] at hZi
  have hs := row_mixed c (by omega) hW hne v hv
  have he := err v e
  rw [show ‖e‖=1 from norm_cutOne (data c) hne,mul_one] at he
  rw [Cx.cutOp_eq_K0 (data c) hne,inner_smul_right,abs_mul,abs_of_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ Cx.Z0 (data c) hne)),
    Cx.K0_expansion (data c) hne (by omega),inner_sub_right,inner_add_right,inner_add_right,inner_smul_right,hv,
    mul_zero,zero_add,add_sub_assoc,←inner_sub_right]
  have herr := (abs_add_le _ _).trans (add_le_add hs he)
  apply (mul_le_mul hZi herr (abs_nonneg _) (by norm_num)).trans_eq
  ring

include hp hW err in
private theorem centered (v : Space p) (hI : Layer.Invariant (data c) v) (hv : ⟪cutOne (data c) hne,v⟫_ℝ=0) :
    ⟪v,cutOp (data c) hne v⟫_ℝ ≤ (1/1000)*‖v‖^2 := by
  have hZ := normalizer c hp hW hne err
  rw [Cx.cutOp_eq_K0 (data c) hne,inner_smul_right,←div_eq_inv_mul,div_le_iff₀ (by linarith),
    Cx.K0_expansion (data c) hne (by omega),hv,zero_smul,zero_add,
    inner_sub_right,inner_add_right,Layer.star_centered (data c) hne v hI hv,zero_add,←inner_sub_right]
  have he := (le_abs_self _).trans (err v v)
  rw [←sq] at he
  have hpR : (140737488355328:ℝ) ≤ p := by exact_mod_cast hp
  have hfee : 3690150000/(p:ℝ) ≤ (1/1000)*(999/1000) := by
    rw [div_le_iff₀ (by linarith : 0 < (p:ℝ))]; linarith
  have hsc := hfee.trans (mul_le_mul_of_nonneg_left hZ (by norm_num : 0 ≤ (1/1000:ℝ)))
  exact he.trans ((mul_le_mul_of_nonneg_right hsc (sq_nonneg _)).trans_eq (by ring))

include hp hW err in
theorem positive_of_error (v : Space p) :
    ⟪v,cutOp (data c) hne v⟫_ℝ ≤ (1+(upperBudget c:ℝ)/(p:ℝ))*‖v‖^2 := by
  apply (Layer.upper (data c) hne (by norm_num) (mixed c hp hW hne err) (centered c hp hW hne err) v).trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply add_le_add_right
  have hpR : (11800000:ℝ)^2 ≤ p := by
    exact_mod_cast (show 11800000^2 ≤ 2^47 by decide +kernel).trans hp
  have hr : rp p ≤ 1/11800000 := by
    simpa only [rp,one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<11800000)
      ((Real.le_sqrt (by norm_num) (by positivity)).mpr hpR)
  have hr0 : 0 ≤ rp p := by unfold rp; positivity
  rw [div_eq_mul_inv (3690150000+(corr c:ℝ)),div_eq_mul_inv (upperBudget c:ℝ),←rp_sq]
  let b := 3690150000+(corr c:ℝ)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hm : 0 ≤ (lead c:ℝ)+b*rp p := by positivity
  have he := pow_le_pow_left₀ hm (add_le_add_right (mul_le_mul_of_nonneg_left hr hb) (lead c:ℝ)) 2
  calc _ = (((lead c:ℝ)+b*rp p)^2/(999/1000)^2/(1-1/1000))*(rp p)^2 := by dsimp only [b]; ring
       _ ≤ _ := by
         apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
         rw [div_le_iff₀ (by norm_num),div_le_iff₀ (by norm_num)]
         apply he.trans
         cases c <;> norm_num [b,lead,corr,upperBudget]

include hW in
theorem err_form (h4 : FourCycleBound p) (v u : Space p) (hp : 2^47 ≤ p) :
    |⟪v,Cx.nsOp (data c) hne u-Cx.collOp (data c) hne u⟫_ℝ| ≤ (3690150000/(p:ℝ))*(‖v‖*‖u‖) := by
  have he := (norm_sub_le _ _).trans (add_le_add (nonstar_count c hp hW h4 hne u) (collision_count c hp hW hne u))
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans_eq (by ring))

def published (c : Kind) (hi : Bool) : UpperCapsPaper.CapRow :=
  if hi then UpperCapsPaper.nonroot48 (cutCap c) else UpperCapsPaper.nonroot47 (cutCap c)

theorem selected_positive (hi : Bool) (w : Target.Weil) (f : Target.FourCycle) (hp : 2^47 ≤ p)
    (hne : (injLabellings (ZMod p) (data c).G).Nonempty) (v : Space p) :
    ⟪v,cutOp (data c) hne v⟫_ℝ ≤ (1+((published c hi).B:ℝ)/p)*‖v‖^2 := by
  have hW := weilBound_of_target w p (by omega)
  have h4 := DLK.fourCycleBound f (p:=p) (by omega)
  apply (positive_of_error c hp hW hne (fun v u => err_form c hW hne h4 v u hp) v).trans
  have hB : (upperBudget c:ℚ) ≤ (published c hi).B := by cases c <;> cases hi <;> decide +kernel
  have hBR := (Rat.cast_le (K:=ℝ)).mpr hB
  push_cast at hBR
  exact mul_le_mul_of_nonneg_right (add_le_add_right (div_le_div_of_nonneg_right hBR (Nat.cast_nonneg p)) _) (sq_nonneg _)

end Sarkozy.RecordInduction.UpperPrime.DoubleChamber
