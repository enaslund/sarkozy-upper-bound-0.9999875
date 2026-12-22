module

public import Supplement.SelectedUpperRootHistoricalSchur

/-! The scalar Schur calculation is independent of which 36-site cut provides
the star, residual and normalizer estimates. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.LowClosing

open Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.Spectral Sarkozy.Labellings Sarkozy.InfluenceGlue
open scoped InnerProductSpace

theorem forms (c : Cut) {p : ℕ} [Fact p.Prime] (hp : 2^46≤p) (hp3 : p%4=3)
    (hw : WeilBound (ZMod p)) (hne : (injLabellings (ZMod p) (physical c).G).Nonempty)
    {q m R z mix ε g B : ℝ}
    (hr : rp p≤q) (hR : 0≤R) (hz : 0<z) (hε : ε<1) (hε0 : 0≤ε) (hg : 0≤g)
    (mix_eq : mix=(m+R)/z) (eps_eq : ε=R*q/z)
    (ha : (rawPrice c:ℝ)*(1+(featurePrice:ℝ)*q)+R ≤ g*z)
    (hi : R+mix^2*q*z≤g*z) (hB : mix^2/(1-ε) ≤ B)
    (hZ : z ≤ Cx.Z0 (physical c) hne)
    (hstar : let H := l2Map ((physical c).halfLaw hne) (star c p)
             let e := cutOne (physical c) hne
             ‖H-⟪e,H⟫_ℝ • e‖ ≤ rp p*m)
    (residual : ∀ u v : Space c p, |⟪u,Cx.nsOp (physical c) hne v-Cx.collOp (physical c) hne v⟫_ℝ|
        ≤ (R*rp p)*‖u‖*‖v‖) (v : Space c p) :
    -(g*rp p)*‖v‖^2 ≤ ⟪v,cutOp (physical c) hne v⟫_ℝ ∧
      ⟪v,cutOp (physical c) hne v⟫_ℝ ≤ (1+B/p)*‖v‖^2 := by
  let D := physical c
  let e := cutOne D hne
  let H := l2Map (D.halfLaw hne) (star c p)
  have hp2 : p≠2 := by omega
  have hr0 : 0≤rp p := by unfold rp; positivity
  have hmix (u : Space c p) (hu : ⟪u,e⟫_ℝ=0) :
      |⟪u,cutOp D hne e⟫_ℝ| ≤ (mix*rp p)*‖u‖ := by
    have hs : |⟪u,starOp D hne e⟫_ℝ| ≤ (rp p*m)*‖u‖ := by
      rw [stars_c _ hp2 hne,inner_add_right,inner_smul_right,hu,mul_zero,add_zero]
      have hc := abs_real_inner_le_norm u (H-⟪e,H⟫_ℝ • e)
      rw [inner_sub_right,inner_smul_right,hu,mul_zero,sub_zero] at hc
      exact hc.trans ((mul_le_mul_of_nonneg_left hstar (norm_nonneg u)).trans_eq (mul_comm ..))
    have he := residual u e
    rw [show ‖e‖=1 from norm_cutOne D hne,mul_one] at he
    rw [Cx.cutOp_eq_K0 _ hne,inner_smul_right,abs_mul,abs_of_nonneg (inv_nonneg.mpr (hz.trans_le hZ).le),
      Cx.K0_expansion _ hne hp2,inner_sub_right,inner_add_right,inner_add_right,inner_smul_right,
      hu,mul_zero,zero_add,add_sub_assoc,←inner_sub_right]
    exact (mul_le_mul (inv_anti₀ hz hZ) ((abs_add_le _ _).trans (add_le_add hs he))
      (abs_nonneg _) (inv_nonneg.mpr hz.le)).trans_eq (by rw [mix_eq]; ring)
  constructor
  · have hrp := (Rat.cast_nonneg (K:=ℝ)).mpr (raw_nonneg c)
    apply Layer.lower_of_star_and_residual D hne hp2 (z:=z) (R:=R*rp p)
      (lam:=rp p*(rawPrice c:ℝ)*(1+(featurePrice:ℝ)*rp p)) (δ:=mix*rp p)
      hz hZ (mul_nonneg hg hr0) (mul_nonneg hR hr0) _ _ _ _ hmix v
    · have hb := (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left
        hr (Nat.cast_nonneg featurePrice)) 1) hrp) R).trans ha
      nlinarith only [mul_le_mul_of_nonneg_right hb hr0]
    · have hb := (add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr
        (sq_nonneg mix)) hz.le) R).trans hi
      nlinarith only [mul_le_mul_of_nonneg_right hb hr0]
    · intro u hu
      linarith only [(abs_le.mp (star_form c hp hp3 hw hne u hu)).1]
    · intro u
      have he := (abs_le.mp (residual u u)).1
      rw [mul_assoc (R*rp p),←sq] at he
      linarith only [he]
  · have h := Layer.upper D hne (δ:=mix*rp p) (ε:=ε) hε hmix (fun u huI hu => by
      rw [Cx.cutOp_eq_K0 D hne,inner_smul_right,←div_eq_inv_mul,div_le_iff₀ (hz.trans_le hZ),Cx.K0_expansion D hne hp2,
        hu,zero_smul,zero_add,inner_sub_right,inner_add_right,Layer.star_centered D hne u huI hu,zero_add,←inner_sub_right]
      have he := (abs_le.mp (residual u u)).2
      rw [mul_assoc (R*rp p),←sq] at he
      have hzq : R*rp p ≤ ε*Cx.Z0 D hne := calc
        _ ≤ R*q := mul_le_mul_of_nonneg_left hr hR
        _ = ε*z := by rw [eps_eq]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hZ hε0
      exact he.trans ((mul_le_mul_of_nonneg_right hzq (sq_nonneg ‖u‖)).trans_eq (by ring))) v
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply add_le_add_right
    rw [mul_pow,rp_sq,div_eq_mul_inv B]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hB (by positivity))

end Sarkozy.RecordInduction.UpperPrime.RootFrame.LowClosing
