module

public import Supplement.SelectedUpperFEStars
public import Supplement.SelectedUpperFECollisionCount
public import Supplement.SelectedUpperFEClassBounds

/-! FE22 on translation-invariant vectors. The two-edge errors give the
centered compression and the off-diagonal entry at order (1/p). -/
@[expose] public section

namespace Sarkozy.RecordInduction.UpperPrime.FE

open Sarkozy.Labellings Sarkozy.SpectralD Sarkozy.InfluenceGlue Sarkozy.Extraction Sarkozy.ExtractionK
open scoped InnerProductSpace

variable {p : ℕ} [Fact p.Prime]
abbrev Space (p : ℕ) := EuclideanSpace ℝ (D.cut.Half → ZMod p)
variable (hp : 2^46 ≤ p) (hW : WeilBound (ZMod p)) (h4 : FourCycleBound p)
  (hne : (injLabellings (ZMod p) D.G).Nonempty)

include hp hW h4

private theorem err_bound (w : Space p) :
    ‖Cx.nsOp D hne w - Cx.collOp D hne w‖ ≤ (700/(p:ℝ))*‖w‖ := by
  have hns := Certificate.nonstar_count hp hW h4 hne w
  apply (norm_sub_le _ _).trans ((add_le_add hns (collision_count hp hW hne w)).trans_eq ?_)
  ring

theorem err_form (v w : Space p) :
    |⟪v,Cx.nsOp D hne w - Cx.collOp D hne w⟫_ℝ| ≤ (700/(p:ℝ))*(‖v‖*‖w‖) := by
  apply (abs_real_inner_le_norm _ _).trans
  apply (mul_le_mul_of_nonneg_left (err_bound hp hW h4 hne w) (norm_nonneg _)).trans_eq
  ring

omit hW h4 in
theorem one_K0 :
    Cx.K0op D hne (Spectral.cutOne D hne) = (1+2*starMean p) • Spectral.cutOne D hne +
      (Cx.nsOp D hne (Spectral.cutOne D hne) - Cx.collOp D hne (Spectral.cutOne D hne)) := by
  rw [Cx.K0_expansion D hne (by omega), star_constant (by omega), real_inner_self_eq_norm_sq,
    Spectral.norm_cutOne,one_pow,add_smul]
  abel

private theorem normalizer : (99/100:ℝ) ≤ Cx.Z0 D hne := by
  let u := Spectral.cutOne D hne
  have hu : ‖u‖ = 1 := Spectral.norm_cutOne D hne
  have h := Cx.inner_K0_one D hne
  rw [one_K0 hp hne,inner_add_right,inner_smul_right,real_inner_self_eq_norm_sq,Spectral.norm_cutOne,
    one_pow,mul_one] at h
  have he := err_form hp hW h4 hne u u
  rw [hu,one_mul,mul_one] at he
  have hpR : (70368744177664 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 < (p:ℝ) := by linarith
  have hfee : 700/(p:ℝ) ≤ 1/1000 := (div_le_iff₀ hp0).mpr (by linarith)
  have hstar : 4608/(p:ℝ) ≤ 1/1000 := (div_le_iff₀ hp0).mpr (by linarith)
  dsimp only [u] at he
  linarith [(abs_le.mp (starMean_bound.trans hstar)).1,(abs_le.mp (he.trans hfee)).1]

theorem mixed (v : Space p) (hv : ⟪v,Spectral.cutOne D hne⟫_ℝ=0) :
    |⟪v,Spectral.cutOp D hne (Spectral.cutOne D hne)⟫_ℝ| ≤ (710/(p:ℝ))*‖v‖ := by
  have hZ := normalizer hp hW h4 hne
  have hZi : (Cx.Z0 D hne)⁻¹ ≤ 71/70 := (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by norm_num; linarith)
  rw [Cx.cutOp_eq_K0,one_K0 hp hne,inner_smul_right,inner_add_right,inner_smul_right,hv,
    mul_zero,zero_add,abs_mul,abs_of_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ Cx.Z0 D hne))]
  have he := err_form hp hW h4 hne v (Spectral.cutOne D hne)
  rw [Spectral.norm_cutOne,mul_one] at he
  exact (mul_le_mul hZi he (abs_nonneg _) (by norm_num)).trans_eq (by ring)

private theorem centered (v : Space p) (hinv : Invariant v) (hv : ⟪Spectral.cutOne D hne,v⟫_ℝ=0) :
    |⟪v,Spectral.cutOp D hne v⟫_ℝ| ≤ (1/4)*‖v‖^2 := by
  have hZ := normalizer hp hW h4 hne
  have hZi : (Cx.Z0 D hne)⁻¹ ≤ 71/70 := (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by norm_num; linarith)
  rw [Cx.cutOp_eq_K0,inner_smul_right,Cx.K0_expansion D hne (by omega),hv,zero_smul,zero_add,
    inner_sub_right,inner_add_right,star_centered hne v hinv hv,zero_add,←inner_sub_right,
    abs_mul,abs_of_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ Cx.Z0 D hne))]
  have hpR : (70368744177664:ℝ) ≤ p := by exact_mod_cast hp
  have hfee : (71/70)*(700/(p:ℝ)) ≤ 1/4 := by
    rw [←mul_div_assoc,div_le_iff₀ (by linarith : 0 < (p:ℝ))]
    linarith
  calc _ ≤ (71/70)*((700/(p:ℝ))*(‖v‖*‖v‖)) :=
          mul_le_mul hZi (err_form hp hW h4 hne v v) (abs_nonneg _) (by norm_num)
       _ = ((71/70)*(700/(p:ℝ))) * ‖v‖^2 := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right hfee (sq_nonneg _)

theorem invariant_upper (v : Space p) (hinv : Invariant v) :
    ⟪v,Spectral.cutOp D hne v⟫_ℝ ≤ (1+(4/3)*(710/(p:ℝ))^2)*‖v‖^2 := by
  let e := Spectral.cutOne D hne
  let T := Spectral.cutOp D hne
  let a := ⟪e,v⟫_ℝ
  let u := v-a • e
  have he : ‖e‖ = 1 := Spectral.norm_cutOne D hne
  have hee : ⟪e,e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,he,one_pow]
  have heu : ⟪e,u⟫_ℝ = 0 := by dsimp only [u]; rw [inner_sub_right,inner_smul_right,hee,mul_one]; exact sub_self _
  have hue : ⟪u,e⟫_ℝ = 0 := (real_inner_comm _ _).trans heu
  have hv : v = a • e + u := by dsimp only [u]; abel
  have huI : Invariant u := by
    intro c x
    simp only [u,e,PiLp.sub_apply,PiLp.smul_apply,Spectral.cutOne,l2Map_ofLp,hinv c x,weight_shift hne c x]
  have hsplit : ‖v‖^2 = a^2 + ‖u‖^2 := by
    have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜:=ℝ) (a • e) u
      (by rw [real_inner_smul_left,heu,mul_zero])
    rw [←hv,norm_smul,he,mul_one,Real.norm_eq_abs] at hpy
    nlinarith only [hpy,sq_abs a]
  have hq : ⟪v,T v⟫_ℝ = a^2 + 2*a*⟪u,T e⟫_ℝ + ⟪u,T u⟫_ℝ := by
    conv_lhs => rw [hv]
    simp only [map_add,map_smul,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
    have hmean : ⟪e,T e⟫_ℝ=1 := Spectral.cutOp_mean D hne
    have hs : ⟪e,T u⟫_ℝ=⟪u,T e⟫_ℝ := ((Spectral.cutOp_isSymmetric D hne e u).symm).trans (real_inner_comm _ _)
    rw [hmean,hs]
    ring
  let δ := 710/(p:ℝ)
  have hm : |⟪u,T e⟫_ℝ| ≤ δ*‖u‖ := mixed hp hW h4 hne u hue
  have hc : ⟪u,T u⟫_ℝ ≤ (1/4)*‖u‖^2 := (le_abs_self _).trans (centered hp hW h4 hne u huI heu)
  have hcross : a*⟪u,T e⟫_ℝ ≤ |a| * (δ*‖u‖) :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left hm (abs_nonneg a)))
  change ⟪v,T v⟫_ℝ ≤ (1+(4/3)*δ^2)*‖v‖^2
  rw [hq,hsplit]
  have hy : (4/3)*δ^2*a^2 + (3/4)*‖u‖^2 - 2 * |a| *(δ*‖u‖) ≥ 0 := by
    have hh : (2*δ*|a|)^2 = (2*δ)^2*a^2 := by rw [mul_pow,sq_abs]
    nlinarith only [sq_nonneg (2*δ*|a|-3/2*‖u‖),hh]
  nlinarith only [hcross,hc,hy,mul_nonneg (sq_nonneg δ) (sq_nonneg ‖u‖)]

end Sarkozy.RecordInduction.UpperPrime.FE
