module

public import Supplement.SelectedUpperChamberStarForm
public import Supplement.SelectedUpperChamberSchur

/-! Lower Rayleigh estimates for the two chamber cuts, using their
signed feature matrices and the two certified anchor prices. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.Chamber

open Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.Spectral Sarkozy.Labellings
open scoped InnerProductSpace

def mixedPrice (c : Kind) : ℚ := starPrice c + 1/100
def loss (c : Kind) (hi : Bool) : ℚ := (mixedPrice c)^2/(scale hi)
def centeredPrice (c : Kind) (hi : Bool) : ℚ := (row c hi).g - loss c hi

variable (c : Kind) (hi : Bool) {p : ℕ} [Fact p.Prime]
  (hp : anchor hi ≤ p) (hp3 : p%4=3) (hW : WeilBound (ZMod p))
  (hne : (injLabellings (ZMod p) (data c).G).Nonempty)
  (err : ∀ v u : Space p, |⟪v,Cx.nsOp (data c) hne u-Cx.collOp (data c) hne u⟫_ℝ| ≤
    ((errPrice c:ℝ)/(p:ℝ))*(‖v‖*‖u‖))

include hp hp3 hW err in
private theorem lower_centered (v : Space p) (hv : ⟪cutOne (data c) hne,v⟫_ℝ=0) :
    -((centeredPrice c hi:ℝ)*rp p) * ‖v‖^2 ≤ ⟪v,cutOp (data c) hne v⟫_ℝ := by
  have h46 := (anchor46 hi).trans hp
  have hr : 0 ≤ rp p := by unfold rp; positivity
  have hr' := anchor_rate hi hp
  have hz := normalizer c hi hp hW hne err
  have hzPos : 0 < (zPrice c hi:ℝ) := (Rat.cast_pos (K:=ℝ)).mpr (zPrice_pos c hi)
  have hz0 : 0 < Cx.Z0 (data c) hne := hzPos.trans_le hz
  have hd := star_form c h46 hp3 hW hne v hv
  have he := err v v
  rw [←sq,div_eq_mul_inv,←rp_sq] at he
  have hrat : (Frame.rawPrice c)*(1+(Frame.featurePrice c:ℚ)/(scale hi)) + (errPrice c:ℚ)/(scale hi) ≤
      (centeredPrice c hi)*(zPrice c hi) := by cases c <;> cases hi <;> decide +kernel
  have hR := (Rat.cast_le (K:=ℝ)).mpr hrat
  push_cast at hR
  rw [div_eq_mul_inv,div_eq_mul_inv] at hR
  have hrp := (Rat.cast_nonneg (K:=ℝ)).mpr (Frame.rawPrice_nonneg c)
  have hC : 0 ≤ centeredPrice c hi := by cases c <;> cases hi <;> decide +kernel
  have hc0 := (Rat.cast_nonneg (K:=ℝ)).mpr hC
  have hcost := (add_le_add (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg (Frame.featurePrice c))) 1) hrp)
    (mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg (errPrice c)))).trans hR
  have hscalar : rp p*(Frame.rawPrice c:ℝ)*(1+(Frame.featurePrice c:ℝ)*rp p)+(errPrice c:ℝ)*(rp p)^2 ≤
      ((centeredPrice c hi:ℝ)*rp p)*Cx.Z0 (data c) hne := by
    have h := mul_le_mul_of_nonneg_left hcost hr
    have h' := mul_le_mul_of_nonneg_left hz (mul_nonneg hc0 hr)
    nlinarith only [h,h']
  rw [Cx.cutOp_eq_K0,inner_smul_right,←div_eq_inv_mul,le_div_iff₀ hz0,
    Cx.K0_expansion (data c) hne (by omega),hv,zero_smul,zero_add,inner_sub_right,inner_add_right,
    add_sub_assoc,←inner_sub_right]
  have hh := mul_le_mul_of_nonneg_right hscalar (sq_nonneg ‖v‖)
  linarith only [(abs_le.mp hd).1,(abs_le.mp he).1,hh]

include hp hp3 hW err in
theorem lower_of_error (v : Space p) :
    -(((row c hi).g:ℝ)*rp p)*‖v‖^2 ≤ ⟪v,cutOp (data c) hne v⟫_ℝ := by
  let e := Spectral.cutOne (data c) hne
  let T := Spectral.cutOp (data c) hne
  let a := ⟪e,v⟫_ℝ
  let u := v-a • e
  let δ := (mixedPrice c:ℝ)*rp p
  have hrate := anchor_rate hi hp
  have hr0 : 0 ≤ rp p := by unfold rp; positivity
  have he : ‖e‖=1 := Spectral.norm_cutOne (data c) hne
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
    have hmean : ⟪e,T e⟫_ℝ=1 := Spectral.cutOp_mean (data c) hne
    have hs : ⟪e,T u⟫_ℝ=⟪u,T e⟫_ℝ := ((Spectral.cutOp_isSymmetric (data c) hne e u).symm).trans (real_inner_comm _ _)
    rw [hmean,hs]
    ring
  have hm : |⟪u,T e⟫_ℝ| ≤ δ*‖u‖ := by
    apply (mixed c hi hp hW hne err u hu).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    dsimp only [δ]
    have hzPos : 0 < (zPrice c hi:ℝ) := (Rat.cast_pos (K:=ℝ)).mpr (zPrice_pos c hi)
    rw [div_le_iff₀ hzPos,div_eq_mul_inv (errPrice c:ℝ),←rp_sq]
    have hm : (starPrice c:ℚ)+(errPrice c:ℚ)/(scale hi) ≤ mixedPrice c * zPrice c hi := by
      cases c <;> cases hi <;> decide +kernel
    have hM := (Rat.cast_le (K:=ℝ)).mpr hm
    push_cast at hM
    rw [div_eq_mul_inv] at hM
    have h' := mul_le_mul_of_nonneg_right ((add_le_add_right (mul_le_mul_of_nonneg_left hrate
      (Nat.cast_nonneg (errPrice c))) (starPrice c:ℝ)).trans hM) hr0
    nlinarith only [h']
  have hm2 : ⟪u,T e⟫_ℝ^2 ≤ δ^2*‖u‖^2 := by
    rw [←mul_pow,←sq_abs ⟪u,T e⟫_ℝ]
    exact pow_le_pow_left₀ (abs_nonneg _) hm 2
  have hδ : δ^2 ≤ (loss c hi:ℝ)*rp p := by
    dsimp only [δ,loss]
    push_cast
    rw [div_eq_mul_inv,mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrate hr0) (sq_nonneg (mixedPrice c:ℝ))]
  have hc := lower_centered c hi hp hp3 hW hne err u h0
  change _ ≤ ⟪u,T u⟫_ℝ at hc
  change _ ≤ ⟪v,T v⟫_ℝ
  rw [hq,hsplit]
  have hr : 0 ≤ rp p := by unfold rp; positivity
  have hg : 0 ≤ (row c hi).g := by cases c <;> cases hi <;> decide +kernel
  have hgR := (Rat.cast_nonneg (K:=ℝ)).mpr hg
  unfold centeredPrice at hc
  push_cast at hc
  nlinarith only [hc,hm2,mul_le_mul_of_nonneg_right hδ (sq_nonneg ‖u‖),
    sq_nonneg (a+⟪u,T e⟫_ℝ),mul_nonneg (mul_nonneg hgR hr) (sq_nonneg a)]

end Sarkozy.RecordInduction.UpperPrime.Chamber
