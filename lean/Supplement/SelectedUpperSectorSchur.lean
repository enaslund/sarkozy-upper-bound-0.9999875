module

public import Supplement.SelectedUpperTranslationLower
public import Sarkozy.SpectralD.CxExpansion

/-! A negative Rayleigh estimate for a physical cut. The centred star price
enters only off the translation-invariant sector, and the square of the mixed
constant enters only on the invariant sector. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.Layer

open Finset Sarkozy.Labellings Sarkozy.SpectralD Sarkozy.InfluenceGlue Sarkozy.Spectral
open scoped InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V] (D : Cuts.SpecData V) {p : ℕ} [Fact p.Prime]
  (hne : (injLabellings (ZMod p) D.G).Nonempty)

private theorem centered_lower (hp : p≠2) {z g R lam : ℝ} (hz : 0 < z) (hnorm : z ≤ Cx.Z0 D hne)
    (hg : 0 ≤ g) (hc : lam+R ≤ g*z) (v : EuclideanSpace ℝ (D.cut.Half → ZMod p))
    (hv : ⟪cutOne D hne,v⟫_ℝ=0) (hstar : -lam*‖v‖^2 ≤ ⟪v,starOp D hne v⟫_ℝ)
    (hrem : -R*‖v‖^2 ≤ ⟪v,Cx.nsOp D hne v-Cx.collOp D hne v⟫_ℝ) :
    -g*‖v‖^2 ≤ ⟪v,cutOp D hne v⟫_ℝ := by
  rw [Cx.cutOp_eq_K0 D hne,inner_smul_right,←div_eq_inv_mul,le_div_iff₀ (hz.trans_le hnorm),
    Cx.K0_expansion D hne hp,hv,zero_smul,zero_add,inner_sub_right,inner_add_right,add_sub_assoc,←inner_sub_right]
  have h := mul_le_mul_of_nonneg_right (hc.trans (mul_le_mul_of_nonneg_left hnorm hg)) (sq_nonneg ‖v‖)
  linarith only [hstar,hrem,h]

theorem lower_of_star_and_residual (hp : p≠2) {z g R lam δ : ℝ} (hz : 0 < z) (hnorm : z ≤ Cx.Z0 D hne)
    (hg : 0 ≤ g) (hR : 0 ≤ R) (hother : lam+R ≤ g*z) (hinv : R ≤ (g-δ^2)*z)
    (star : ∀ v, ⟪cutOne D hne,v⟫_ℝ=0 → -lam*‖v‖^2 ≤ ⟪v,starOp D hne v⟫_ℝ)
    (residual : ∀ v, -R*‖v‖^2 ≤ ⟪v,Cx.nsOp D hne v-Cx.collOp D hne v⟫_ℝ)
    (mixed : ∀ v, ⟪v,cutOne D hne⟫_ℝ=0 → |⟪v,cutOp D hne (cutOne D hne)⟫_ℝ| ≤ δ*‖v‖)
    (v : EuclideanSpace ℝ (D.cut.Half → ZMod p)) : -g*‖v‖^2 ≤ ⟪v,cutOp D hne v⟫_ℝ := by
  apply lower_by_sector D hne g _ (fun t ht => centered_lower D hne hp hz hnorm hg hother t ht (star t ht) (residual t)) v
  intro y hy
  let e := cutOne D hne
  let T := cutOp D hne
  let a := ⟪e,y⟫_ℝ
  let u := y-a • e
  have he : ‖e‖=1 := norm_cutOne D hne
  have h11 : ⟪e,e⟫_ℝ=1 := by rw [real_inner_self_eq_norm_sq,he,one_pow]
  have h0 : ⟪e,u⟫_ℝ=0 := by dsimp only [u]; rw [inner_sub_right,inner_smul_right,h11,mul_one]; exact sub_self _
  have hu : ⟪u,e⟫_ℝ=0 := (real_inner_comm _ _).trans h0
  have huI : Invariant D u := (invariantSubmodule D).sub_mem hy ((invariantSubmodule D).smul_mem a (one_invariant D hne))
  have hs : 0 ≤ g-δ^2 := (nonneg_of_mul_nonneg_left (hR.trans hinv) hz)
  have hctr := centered_lower D hne hp hz hnorm hs (lam:=0) (by simpa only [zero_add] using hinv)
    u h0 (by rw [star_centered D hne u huI h0]; simp) (residual u)
  have hsplit : y=a • e + u := by dsimp only [u]; abel
  have hn : ‖y‖^2 = a^2+‖u‖^2 := by
    have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜:=ℝ) (a • e) u
      (by rw [real_inner_smul_left,h0,mul_zero])
    rw [←hsplit,norm_smul,he,mul_one,Real.norm_eq_abs] at hpy
    nlinarith only [hpy,sq_abs a]
  have hq : ⟪y,T y⟫_ℝ = a^2+2*a*⟪u,T e⟫_ℝ+⟪u,T u⟫_ℝ := by
    conv_lhs => rw [hsplit]
    simp only [map_add,map_smul,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
    have hc : ⟪e,T e⟫_ℝ=1 := cutOp_mean D hne
    have hsym : ⟪e,T u⟫_ℝ=⟪u,T e⟫_ℝ := ((cutOp_isSymmetric D hne e u).symm).trans (real_inner_comm _ _)
    rw [hc,hsym]
    ring
  have hm : ⟪u,T e⟫_ℝ^2 ≤ δ^2*‖u‖^2 := by
    rw [←mul_pow,←sq_abs ⟪u,T e⟫_ℝ]
    exact pow_le_pow_left₀ (abs_nonneg _) (mixed u hu) 2
  change -g*‖y‖^2 ≤ ⟪y,T y⟫_ℝ
  change -(g-δ^2)*‖u‖^2 ≤ ⟪u,T u⟫_ℝ at hctr
  rw [hn,hq]
  nlinarith only [hctr,hm,sq_nonneg (a+⟪u,T e⟫_ℝ),mul_nonneg hg (sq_nonneg a)]

end Sarkozy.RecordInduction.UpperPrime.Layer
