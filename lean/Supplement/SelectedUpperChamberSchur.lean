module

public import Supplement.SelectedUpperChamberStars
public import Sarkozy.UpperCapsPaper.TableData
public import Supplement.SelectedUpperChamberCollisionCount

/-! Both chamber anchors use the Schur estimate on the simultaneous translation invariant subspace. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.Chamber

open Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.Spectral Sarkozy.Labellings Sarkozy.InfluenceGlue Sarkozy.Extraction
open scoped InnerProductSpace
def anchor (hi : Bool) : ℕ := if hi then 2^48 else 2^47
def scale (hi : Bool) : ℕ := if hi then 16770000 else 11860000
def row (c : Kind) (hi : Bool) : UpperCapsPaper.CapRow :=
  if hi then UpperCapsPaper.nonroot48 (cutCap c) else UpperCapsPaper.nonroot47 (cutCap c)
def errPrice (c : Kind) := 2385+collisionPrice c
def zPrice (c : Kind) (hi : Bool) : ℚ := 1-((2*starPrice c+1:ℚ)/(scale hi))

variable {p : ℕ} [Fact p.Prime] (c : Kind) (hi : Bool)
theorem anchor46 : 2^46 ≤ anchor hi := by cases hi <;> decide +kernel
omit [Fact p.Prime] in
theorem anchor_rate (hp : anchor hi ≤ p) : rp p ≤ ((scale hi:ℝ))⁻¹ := by
  have hscale : (scale hi)^2 ≤ anchor hi := by cases hi <;> decide +kernel
  have hsn : (0:ℝ)<scale hi := by cases hi <;> norm_num [scale]
  have ha : (scale hi:ℝ)^2 ≤ (p:ℝ) := by exact_mod_cast hscale.trans hp
  simpa only [rp, one_div] using one_div_le_one_div_of_le hsn
    ((Real.le_sqrt hsn.le (by positivity)).mpr ha)

theorem zPrice_pos : 0 < zPrice c hi := by cases c <;> cases hi <;> decide +kernel

variable (hp : anchor hi ≤ p) (hW : WeilBound (ZMod p))
  (hne : (injLabellings (ZMod p) (data c).G).Nonempty)
  (err : ∀ v u : Space p, |⟪v,Cx.nsOp (data c) hne u-Cx.collOp (data c) hne u⟫_ℝ| ≤ ((errPrice c:ℝ)/(p:ℝ))*(‖v‖*‖u‖))

include hp hW err in
theorem normalizer : (zPrice c hi:ℝ) ≤ Cx.Z0 (data c) hne := by
  have h46 := (anchor46 hi).trans hp
  let e := cutOne (data c) hne
  have hu : ‖e‖=1 := norm_cutOne (data c) hne
  have hh : ⟪e,e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,hu,one_pow]
  have h := Cx.inner_K0_one (data c) hne
  rw [Cx.K0_expansion (data c) hne (by omega),stars_c (data c) (by omega) hne] at h
  change ⟪e, ⟪e,e⟫_ℝ • e + (l2Map ((data c).halfLaw hne) (star c p) + _ • e) + _ - _⟫_ℝ = _ at h
  rw [hh,one_smul,inner_sub_right,inner_add_right,inner_add_right,inner_add_right,inner_smul_right,hh,mul_one] at h
  have he := err e e
  rw [inner_sub_right,hu,mul_one,mul_one] at he
  have hs := row_mean c (by omega) hW hne
  change |⟪e,l2Map ((data c).halfLaw hne) (star c p)⟫_ℝ| ≤ _ at hs
  have hfee : 2*((pairPrice c:ℝ)/(p:ℝ))+(errPrice c:ℝ)/p ≤ rp p := by
    rw [div_eq_mul_inv,div_eq_mul_inv,←rp_sq]
    have hnum : 2*(pairPrice c:ℝ)+(errPrice c:ℝ) ≤ 4000 := by cases c <;> norm_num [pairPrice,errPrice,collisionPrice]
    have hr : rp p ≤ 1/8388608 := FE.rate h46
    have hr0 : 0 ≤ rp p := by unfold rp; positivity
    have hm := mul_le_mul hnum hr hr0 (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_right (hm.trans (by norm_num : (4000:ℝ)*(1/8388608) ≤ 1)) hr0]
  have hc := mul_le_mul_of_nonneg_left (anchor_rate hi hp) (by positivity : 0 ≤ 2*(starPrice c:ℝ)+1)
  change (zPrice c hi : ℝ) ≤ _
  unfold zPrice
  push_cast
  rw [div_eq_mul_inv]
  linarith only [h,(abs_le.mp hs).1,(abs_le.mp he).1,hfee,hc]

include hp hW err in
theorem mixed (v : Space p) (hv : ⟪v,cutOne (data c) hne⟫_ℝ=0) :
    |⟪v,cutOp (data c) hne (cutOne (data c) hne)⟫_ℝ| ≤
      (((starPrice c:ℝ)*rp p+(errPrice c:ℝ)/(p:ℝ))/(zPrice c hi:ℝ))*‖v‖ := by
  have h46 := (anchor46 hi).trans hp
  let e := cutOne (data c) hne
  have hZ := normalizer c hi hp hW hne err
  have hZ0 : (0:ℝ) < zPrice c hi := (Rat.cast_pos (K:=ℝ)).mpr (zPrice_pos c hi)
  have hZi := one_div_le_one_div_of_le ((Rat.cast_pos (K:=ℝ)).mpr (zPrice_pos c hi)) hZ
  rw [one_div,one_div] at hZi
  have hs := row_mixed c (by omega) hW hne v hv
  have he := err v e
  rw [show ‖e‖=1 from norm_cutOne (data c) hne,mul_one] at he
  rw [Cx.cutOp_eq_K0,inner_smul_right,abs_mul,abs_of_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ Cx.Z0 (data c) hne)),
    Cx.K0_expansion (data c) hne (by omega),inner_sub_right,inner_add_right,inner_add_right,inner_smul_right,hv,
    mul_zero,zero_add,add_sub_assoc,←inner_sub_right]
  have herr := (abs_add_le _ _).trans (add_le_add hs he)
  apply (mul_le_mul hZi herr (abs_nonneg _) (inv_nonneg.mpr hZ0.le)).trans_eq
  ring

include hp hW err in
private theorem centered (v : Space p) (hI : Layer.Invariant (data c) v) (hv : ⟪cutOne (data c) hne,v⟫_ℝ=0) :
    ⟪v,cutOp (data c) hne v⟫_ℝ ≤ (1/10000000)*‖v‖^2 := by
  have h46 := (anchor46 hi).trans hp
  have hz : (9/10:ℝ) ≤ zPrice c hi := by cases c <;> cases hi <;> norm_num [zPrice,starPrice,scale]
  have hZ := normalizer c hi hp hW hne err
  rw [Cx.cutOp_eq_K0,inner_smul_right,←div_eq_inv_mul,div_le_iff₀ (by linarith),
    Cx.K0_expansion (data c) hne (by omega),hv,zero_smul,zero_add,
    inner_sub_right,inner_add_right,Layer.star_centered (data c) hne v hI hv,zero_add,←inner_sub_right]
  have he := (le_abs_self _).trans (err v v)
  rw [←sq] at he
  have hpR : (70368744177664:ℝ) ≤ p := by exact_mod_cast h46
  have hfee : (errPrice c:ℝ)/(p:ℝ) ≤ (1/10000000)*(zPrice c hi:ℝ) := by
    have hm : (errPrice c:ℝ) ≤ 3500 := by cases c <;> norm_num [errPrice,collisionPrice]
    apply ((div_le_iff₀ (by linarith : 0 < (p:ℝ))).mpr (by linarith : (errPrice c:ℝ) ≤ ((1/10000000)*(9/10))*(p:ℝ))).trans
    linarith
  have hsc := hfee.trans (mul_le_mul_of_nonneg_left hZ (by norm_num : 0 ≤ (1/10000000:ℝ)))
  exact he.trans ((mul_le_mul_of_nonneg_right hsc (sq_nonneg _)).trans_eq (by ring))

include hp hW err in
theorem positive_of_error (v : Space p) :
    ⟪v,cutOp (data c) hne v⟫_ℝ ≤ (1+((row c hi).B:ℝ)/(p:ℝ))*‖v‖^2 := by
  apply (Layer.upper (data c) hne (by norm_num) (mixed c hi hp hW hne err) (centered c hi hp hW hne err) v).trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply add_le_add_right
  have hr := anchor_rate hi hp
  have hr0 : 0 ≤ rp p := by unfold rp; positivity
  have hrat : ((starPrice c:ℚ)+(errPrice c:ℚ)/(scale hi))^2 ≤
      (row c hi).B * (zPrice c hi)^2 * (1-1/10000000) := by cases c <;> cases hi <;> decide +kernel
  have hR := (Rat.cast_le (K:=ℝ)).mpr hrat
  push_cast at hR
  have hmix : (starPrice c:ℝ)+(errPrice c:ℝ)*rp p ≤ (starPrice c:ℝ)+(errPrice c:ℝ)/(scale hi) := by
    rw [div_eq_mul_inv]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)) _
  have hM := pow_le_pow_left₀ (by positivity) hmix 2
  have hZ : 0 < (zPrice c hi:ℝ) := (Rat.cast_pos (K:=ℝ)).mpr (zPrice_pos c hi)
  rw [div_eq_mul_inv (errPrice c:ℝ), div_eq_mul_inv ((row c hi).B:ℝ),←rp_sq]
  calc _ = (((starPrice c:ℝ)+(errPrice c:ℝ)*rp p)^2/(zPrice c hi:ℝ)^2/(1-1/10000000))*(rp p)^2 := by ring
       _ ≤ _ := by
         apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
         rw [div_le_iff₀ (by norm_num),div_le_iff₀ (sq_pos_of_pos hZ)]
         exact hM.trans (hR.trans_eq (by ring))

end Sarkozy.RecordInduction.UpperPrime.Chamber
