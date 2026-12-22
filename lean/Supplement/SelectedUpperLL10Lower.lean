module

public import Supplement.SelectedUpperLL10StarForm
public import Supplement.SelectedUpperLL10Positive
public import Supplement.SelectedUpperChamberSchur

/-! The lower Rayleigh estimate for the LL10 cut from the sharp signed feature matrix
and a 2,796,000/p allowance for the residual. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.LL10

open Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.Spectral Sarkozy.Labellings
open scoped InnerProductSpace

abbrev mixedPrice : ℚ := 1143
abbrev residualPrice : ℕ := 2796000
abbrev zPrice : ℚ := 999/1000
def published (hi : Bool) := if hi then UpperCapsPaper.nonroot48 .LL10 else UpperCapsPaper.nonroot47 .LL10
def loss (hi : Bool) : ℚ := mixedPrice^2/(Chamber.scale hi)
def centeredPrice (hi : Bool) : ℚ := (published hi).g - loss hi

variable (hi : Bool) {p : ℕ} [Fact p.Prime]
  (hp : Chamber.anchor hi ≤ p) (hp3 : p%4=3) (hW : WeilBound (ZMod p))
  (hne : (injLabellings (ZMod p) D.G).Nonempty)
  (err : ∀ v u : Space p, |⟪v,Cx.nsOp D hne u-Cx.collOp D hne u⟫_ℝ| ≤
    ((residualPrice:ℝ)/(p:ℝ))*(‖v‖*‖u‖))

include err in
private theorem coarse_error (v u : Space p) :
    |⟪v,Cx.nsOp D hne u-Cx.collOp D hne u⟫_ℝ| ≤ (1710046000/(p:ℝ))*(‖v‖*‖u‖) :=
  (err v u).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by norm_num [residualPrice]) (Nat.cast_nonneg p)) (by positivity))

include hp hp3 hW err in
private theorem lower_centered (v : Space p) (hv : ⟪cutOne D hne,v⟫_ℝ=0) :
    -((centeredPrice hi:ℝ)*rp p) * ‖v‖^2 ≤ ⟪v,cutOp D hne v⟫_ℝ := by
  have h46 := (Chamber.anchor46 hi).trans hp
  have hr : 0 ≤ rp p := by unfold rp; positivity
  have hr' := Chamber.anchor_rate hi hp
  have hz : (zPrice:ℝ) ≤ Cx.Z0 D hne := by
    simpa only [zPrice,Rat.cast_div,Rat.cast_ofNat] using normalizer (show 2^47 ≤ p from (show 2^47 ≤ Chamber.anchor hi by cases hi <;> decide +kernel).trans hp) hW hne (coarse_error hne err)
  have hzPos : 0 < (zPrice:ℝ) := (Rat.cast_pos (K:=ℝ)).mpr (by decide +kernel : 0 < zPrice)
  have hz0 : 0 < Cx.Z0 D hne := hzPos.trans_le hz
  have hd := star_form h46 hp3 hW hne v hv
  have he := err v v
  rw [←sq,div_eq_mul_inv,←rp_sq] at he
  have hrat : (Frame.rawPrice)*(1+(Frame.featurePrice:ℚ)/(Chamber.scale hi)) + (residualPrice:ℚ)/(Chamber.scale hi) ≤
      (centeredPrice hi)*(zPrice) := by cases hi <;> decide +kernel
  have hR := (Rat.cast_le (K:=ℝ)).mpr hrat
  push_cast at hR
  rw [div_eq_mul_inv,div_eq_mul_inv] at hR
  have hrp := (Rat.cast_nonneg (K:=ℝ)).mpr (Frame.rawPrice_nonneg)
  have hC : 0 ≤ centeredPrice hi := by cases hi <;> decide +kernel
  have hc0 := (Rat.cast_nonneg (K:=ℝ)).mpr hC
  have hcost := (add_le_add (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg (Frame.featurePrice))) 1) hrp)
    (mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg (residualPrice)))).trans hR
  have hscalar : rp p*(Frame.rawPrice:ℝ)*(1+(Frame.featurePrice:ℝ)*rp p)+(residualPrice:ℝ)*(rp p)^2 ≤
      ((centeredPrice hi:ℝ)*rp p)*Cx.Z0 D hne := by
    have h := mul_le_mul_of_nonneg_left hcost hr
    have h' := mul_le_mul_of_nonneg_left hz (mul_nonneg hc0 hr)
    norm_num [zPrice] at h'
    calc _ = rp p*((Frame.rawPrice:ℝ)*(1+(Frame.featurePrice:ℝ)*rp p) + (residualPrice:ℝ)*rp p) := by ring
         _ ≤ _ := h
         _ = ((centeredPrice hi:ℝ)*rp p)*(999/1000) := by ring
         _ ≤ _ := h'
  rw [Cx.cutOp_eq_K0 D hne,inner_smul_right,←div_eq_inv_mul,le_div_iff₀ hz0,
    Cx.K0_expansion D hne (by omega),hv,zero_smul,zero_add,inner_sub_right,inner_add_right,
    add_sub_assoc,←inner_sub_right]
  have hh := mul_le_mul_of_nonneg_right hscalar (sq_nonneg ‖v‖)
  linarith only [(abs_le.mp hd).1,(abs_le.mp he).1,hh]

include hp hp3 hW err in
theorem lower_of_residual (v : Space p) :
    -(((published hi).g:ℝ)*rp p)*‖v‖^2 ≤ ⟪v,cutOp D hne v⟫_ℝ := by
  let e := Spectral.cutOne D hne
  let T := Spectral.cutOp D hne
  let a := ⟪e,v⟫_ℝ
  let u := v-a • e
  let δ := (mixedPrice:ℝ)*rp p
  have hrate := Chamber.anchor_rate hi hp
  have hr0 : 0 ≤ rp p := by unfold rp; positivity
  have he : ‖e‖=1 := Spectral.norm_cutOne D hne
  have h11 : ⟪e,e⟫_ℝ=1 := by rw [real_inner_self_eq_norm_sq,he,one_pow]
  have h0 : ⟪e,u⟫_ℝ=0 := by dsimp only [u]; rw [inner_sub_right,inner_smul_right,h11,mul_one]; exact sub_self _
  have hu : ⟪u,e⟫_ℝ=0 := (real_inner_comm _ _).trans h0
  have hv : v=a • e + u := by dsimp only [u]; abel
  have hsplit : ‖v‖^2 = a^2 + ‖u‖^2 := by
    have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜:=ℝ) (a • e) u
      (by rw [real_inner_smul_left,h0,mul_zero])
    rw [←hv,norm_smul,he,mul_one,Real.norm_eq_abs] at hpy
    nlinarith only [hpy,sq_abs a]
  have hq : ⟪v,T v⟫_ℝ = a^2 + 2*a*⟪u,T e⟫_ℝ + ⟪u,T u⟫_ℝ := by
    conv_lhs => rw [hv]
    simp only [map_add,map_smul,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
    have hmean : ⟪e,T e⟫_ℝ=1 := Spectral.cutOp_mean D hne
    have hs : ⟪e,T u⟫_ℝ=⟪u,T e⟫_ℝ := ((Spectral.cutOp_isSymmetric D hne e u).symm).trans (real_inner_comm _ _)
    rw [hmean,hs]
    ring
  have hm : |⟪u,T e⟫_ℝ| ≤ δ*‖u‖ := by
    apply (mixed ((show 2^47 ≤ Chamber.anchor hi by cases hi <;> decide +kernel).trans hp) hW hne (coarse_error hne err) u hu).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    dsimp only [δ]
    have hzPos : 0 < (zPrice:ℝ) := (Rat.cast_pos (K:=ℝ)).mpr (by decide +kernel : 0 < zPrice)
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<999/1000),div_eq_mul_inv (1710046366:ℝ),←rp_sq]
    have hm : (996:ℚ)+1710046366/(Chamber.scale hi) ≤ mixedPrice*zPrice := by cases hi <;> decide +kernel
    have hM := (Rat.cast_le (K:=ℝ)).mpr hm
    push_cast at hM
    rw [div_eq_mul_inv] at hM
    have h' := mul_le_mul_of_nonneg_right ((add_le_add_right (mul_le_mul_of_nonneg_left hrate
      (by norm_num : (0:ℝ)≤1710046366)) 996).trans hM) hr0
    norm_num [mixedPrice,zPrice] at h' ⊢
    nlinarith only [h']
  have hm2 : ⟪u,T e⟫_ℝ^2 ≤ δ^2*‖u‖^2 := by
    rw [←mul_pow,←sq_abs ⟪u,T e⟫_ℝ]
    exact pow_le_pow_left₀ (abs_nonneg _) hm 2
  have hδ : δ^2 ≤ (loss hi:ℝ)*rp p := by
    dsimp only [δ,loss]
    push_cast
    rw [div_eq_mul_inv,mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrate hr0) (sq_nonneg (mixedPrice:ℝ))]
  have hc := lower_centered hi hp hp3 hW hne err u h0
  change _ ≤ ⟪u,T u⟫_ℝ at hc
  change _ ≤ ⟪v,T v⟫_ℝ
  rw [hq,hsplit]
  have hr : 0 ≤ rp p := by unfold rp; positivity
  have hg : 0 ≤ (published hi).g := by cases hi <;> decide +kernel
  have hgR := (Rat.cast_nonneg (K:=ℝ)).mpr hg
  unfold centeredPrice at hc
  push_cast at hc
  nlinarith only [hc,hm2,mul_le_mul_of_nonneg_right hδ (sq_nonneg ‖u‖),
    sq_nonneg (a+⟪u,T e⟫_ℝ),mul_nonneg (mul_nonneg hgR hr) (sq_nonneg a)]

end Sarkozy.RecordInduction.UpperPrime.LL10
