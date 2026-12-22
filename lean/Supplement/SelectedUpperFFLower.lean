module

public import Supplement.SelectedUpperFFStarForm
public import Supplement.SelectedUpperFFPositive
public import Supplement.SelectedOrbitOperators
public import Sarkozy.DLK.Basic

/-! The lower FF22 eigenvalue on actual prime-field labellings. The finite
star matrix and frame supply the leading term. The two extraction errors,
the normalizer and the coupling to constants are absorbed at the selected
anchors. -/
@[expose] public section

namespace Sarkozy.RecordInduction.UpperPrime.FF

open Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.Labellings Sarkozy.Extraction
open scoped InnerProductSpace
variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private theorem selected_rate (hp : PartV.P3 ≤ p) : rp p ≤ 1/13500000 := by
  have hpR : (13500000:ℝ)^2 ≤ p := by exact_mod_cast (show 13500000^2 ≤ PartV.P3 by decide +kernel).trans hp
  simpa only [rp,one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<13500000)
    ((Real.le_sqrt (by norm_num) (by positivity)).mpr hpR)

private theorem lower_centered (hp : PartV.P3 ≤ p) (hp3 : p%4=3) (hW : WeilBound (ZMod p))
    (h4 : FourCycleBound p) (hne : (injLabellings (ZMod p) D.G).Nonempty) (v : Space p)
    (hv : ⟪Spectral.cutOne D hne,v⟫_ℝ=0) :
    -((3123630/1000000)*rp p) * ‖v‖^2 ≤ ⟪v,Spectral.cutOp D hne v⟫_ℝ := by
  have h46 := (show 2^46 ≤ PartV.P3 by decide +kernel).trans hp
  have hr : 0 ≤ rp p := by unfold rp; positivity
  have hr' := selected_rate hp
  have hz := normalizer h46 hW hne (err_form h46 hW h4 hne)
  have hz0 : 0 < Cx.Z0 D hne := by linarith
  have hd := star_form h46 hp3 hW hne v hv
  have he := err_form h46 hW h4 hne v v
  rw [←sq,div_eq_mul_inv,←rp_sq] at he
  have hcost : (312335/100000:ℝ)*(1+552*rp p) + 1905*rp p ≤
      3123630/1000000*(999999/1000000) := by linarith
  have hscalar : rp p*(312335/100000)*(1+552*rp p)+1905*(rp p)^2 ≤
      ((3123630/1000000)*rp p)*Cx.Z0 D hne := by
    have h := mul_le_mul_of_nonneg_left hcost hr
    have h' := mul_le_mul_of_nonneg_left hz (show 0 ≤ (3123630/1000000)*rp p by positivity)
    nlinarith only [h,h']
  rw [Cx.cutOp_eq_K0,inner_smul_right,←div_eq_inv_mul,le_div_iff₀ hz0,
    Cx.K0_expansion D hne (by omega),hv,zero_smul,zero_add,inner_sub_right,inner_add_right,
    add_sub_assoc,←inner_sub_right]
  have hh := mul_le_mul_of_nonneg_right hscalar (sq_nonneg ‖v‖)
  linarith only [(abs_le.mp hd).1,(abs_le.mp he).1,hh]

/-- The complete physical FF22 lower bound at both anchors. -/
theorem lower (hp : PartV.P3 ≤ p) (hp3 : p%4=3) (hW : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hne : (injLabellings (ZMod p) D.G).Nonempty) (v : Space p) :
    -((3123632/1000000)*rp p)*‖v‖^2 ≤ ⟪v,Spectral.cutOp D hne v⟫_ℝ := by
  let e := Spectral.cutOne D hne
  let T := Spectral.cutOp D hne
  let a := ⟪e,v⟫_ℝ
  let u := v-a • e
  let δ := 5*rp p
  have h46 := (show 2^46 ≤ PartV.P3 by decide +kernel).trans hp
  have hrate := selected_rate hp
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
    apply (mixed h46 hW hne (err_form h46 hW h4 hne) u hu).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    dsimp only [δ]
    rw [div_le_iff₀ (by norm_num),div_eq_mul_inv (1905:ℝ),←rp_sq]
    nlinarith only [mul_le_mul_of_nonneg_left hrate hr0,hr0]
  have hm2 : ⟪u,T e⟫_ℝ^2 ≤ δ^2*‖u‖^2 := by
    rw [←mul_pow,←sq_abs ⟪u,T e⟫_ℝ]
    exact pow_le_pow_left₀ (abs_nonneg _) hm 2
  have hδ : δ^2 ≤ (2/1000000)*rp p := by
    dsimp only [δ]
    nlinarith only [mul_le_mul_of_nonneg_left hrate hr0,hr0]
  have hc := lower_centered hp hp3 hW h4 hne u h0
  change _ ≤ ⟪u,T u⟫_ℝ at hc
  change _ ≤ ⟪v,T v⟫_ℝ
  rw [hq,hsplit]
  have hr : 0 ≤ rp p := by unfold rp; positivity
  nlinarith only [hc,hm2,mul_le_mul_of_nonneg_right hδ (sq_nonneg ‖u‖),
    sq_nonneg (a+⟪u,T e⟫_ℝ),mul_nonneg hr (sq_nonneg a)]

theorem selected_lower (w : Target.Weil) (f : Target.FourCycle)
    (hp3 : p%4=3) (hp : PartV.P3 ≤ p) (hne : (injLabellings (ZMod p) D.G).Nonempty) (v : Space p) :
    -(((commonParams (decide (2^48 ≤ p)) .ff).g:ℝ)*(Real.sqrt p)⁻¹)*‖v‖^2 ≤
      ⟪v,Spectral.cutOp D hne v⟫_ℝ := by
  have h46 : 2^46 ≤ p := (show 2^46 ≤ PartV.P3 by decide +kernel).trans hp
  apply le_trans _ (lower hp hp3 (weilBound_of_target w p (by omega)) (DLK.fourCycleBound f (by omega)) hne v)
  have hg : ∀ b : Bool, (3123632/1000000:ℚ) ≤ (commonParams b .ff).g := by decide +kernel
  have hR := (Rat.cast_le (K:=ℝ)).mpr (hg (decide (2^48 ≤ p)))
  push_cast at hR
  exact mul_le_mul_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_right hR (by unfold rp; positivity))) (sq_nonneg _)

/-- Both physical FF22 estimates, with the active prices at the selected prime. -/
theorem selected_cap (w : Target.Weil) (f : Target.FourCycle) (hp3 : p % 4 = 3)
    (hp : PartV.P3 ≤ p) : CommonPrimeEstimate p (decide (2^48 ≤ p)) .ff :=
  fun hne v => ⟨selected_lower w f hp3 hp hne v,selected_positive w f hp hne v⟩

end Sarkozy.RecordInduction.UpperPrime.FF
