module

public import Supplement.SelectedUpperRootHistoricalExposureBase

/-! Normalization of a positive multiple of a count known to be close to
one in mean square, and the three exact scalar allowances. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.Exposure
open Finset Sarkozy.Labellings Sarkozy.Spectral Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralD.Cx
open DegreeBounds Coincidence.Ordered

theorem relative_of_l2 {A : Type*} [Fintype A] (μ : FiniteLaw A) (C H : A→ℝ)
    {c ε : ℝ} (hc : c≠0) (hε : ε<1) (hε0 : 0≤ε) (hscale : ∀ a,C a=c*H a)
    (hdev : l2 μ (fun a=>H a-1)≤ε) :
    μ.expect (fun a=>(C a/μ.expect C-1)^2) ≤ (ε/(1-ε))^2 := by
  have hs := pow_le_pow_left₀ (l2_nonneg _ _) hdev 2
  rw [l2_sq] at hs
  have hmu := (μ.mean_sq_le_second_moment (fun a=>H a-1)).trans hs
  rw [FiniteLaw.expect_sub,FiniteLaw.expect_const] at hmu
  have hm : 1-ε≤μ.expect H := by linarith only [(abs_le_of_sq_le_sq' hmu hε0).1]
  have hm0 : 0<μ.expect H := by linarith only [hm,hε]
  have hE : μ.expect C=c*μ.expect H := (μ.expect_congr hscale).trans (μ.expect_const_mul _ _)
  have he (a) : (C a/μ.expect C-1)^2=(H a-μ.expect H)^2/(μ.expect H)^2 := by
    rw [hE,hscale]; field_simp [hc,hm0.ne']
  have h := (variance_le_sq_dev μ H 1).trans hs
  rw [μ.expect_congr he,show (fun a=>(H a-μ.expect H)^2/(μ.expect H)^2) = fun a=>(H a-μ.expect H)^2*((μ.expect H)^2)⁻¹ by funext a; rw [div_eq_mul_inv],
    FiniteLaw.expect_mul_const,←div_eq_mul_inv,div_pow]
  exact div_le_div₀ (sq_nonneg _) h (sq_pos_of_pos (sub_pos.mpr hε)) (pow_le_pow_left₀ (by linarith) hm 2)

def allowance (i : I) : ℚ := 5000000*q i

private theorem risk_checks (i : I) : 0≤allowance i ∧ allowance i<1 ∧ (allowance i/(1-allowance i))^2≤localPrice i := by
  cases i <;> decide +kernel

variable {p : ℕ} [Fact p.Prime]

theorem allowed_card (i : I) (hp : HistoricalGrid.floor (stage i)≤p) (hw : WeilBound (ZMod p))
    (j : Site .layer) (x : Site .layer→ZMod p) (hx : x∈injLabellings (ZMod p) Root.LL22.halfGraph) :
    (p:ℝ)≤1025*(allowed j x).card := by
  have hp0 : (0:ℝ)≤p := Nat.cast_nonneg p
  have he : TraceMixing.coarseErr p 10 36≤1/10000 := by
    rw [←coarseError_eq_coarseErr hp0]
    apply (Low.err_bound (q i) (rate i hp) 10 36).trans
    have h := (Rat.cast_le (K:=ℝ)).mpr (local_checks i).1
    push_cast at h
    exact h
  have h := (allowedSet_coarse Root.LL22 hw hx j).1
  rw [show (Root.LL22.Nset j).card=10 from Root.LL22_r_exact j,Root.LL22_card_half] at h
  norm_num only [Nat.cast_ofNat] at h
  change (p:ℝ)/1024*(1-TraceMixing.coarseErr p 10 36)≤((allowed j x).card:ℝ) at h
  nlinarith only [h,mul_le_mul_of_nonneg_left he hp0,hp0]

theorem local_variance (i : I) (j : Site .layer) (x : Site .layer→ZMod p) [Nonempty (allowed j x)]
    (H : (allowed j x)→ℝ) {c : ℝ} (hc : c≠0) (hscale : ∀ a : allowed j x,completions j x a.val=c*H a)
    (hdev : l2 (FiniteLaw.uniform (allowed j x)) (fun a=>H a-1)≤(allowance i:ℝ)) :
    relativeVariance j x≤(localPrice i:ℝ) := by
  let μ := FiniteLaw.uniform (allowed j x)
  let C := fun a : allowed j x=>completions j x a.val
  have hμ : μ.expect C=average j x := by
    rw [FiniteLaw.expect_uniform,Fintype.card_coe]
    exact congrArg (· /((allowed j x).card:ℝ)) (sum_attach _ (fun a=>completions j x a))
  have h0 := (Rat.cast_nonneg (K:=ℝ)).mpr (risk_checks i).1
  have h1 := (Rat.cast_lt (K:=ℝ)).mpr (risk_checks i).2.1
  push_cast at h1
  have h := relative_of_l2 μ C H hc h1 h0 hscale hdev
  have hprice := (Rat.cast_le (K:=ℝ)).mpr (risk_checks i).2.2
  push_cast at hprice
  apply le_trans _ (h.trans hprice)
  rw [hμ,FiniteLaw.expect_uniform,Fintype.card_coe]
  apply le_of_eq
  unfold relativeVariance
  exact congrArg (· /((allowed j x).card:ℝ)) (sum_attach _ (fun a=>(completions j x a/average j x-1)^2)).symm

end Sarkozy.RecordInduction.UpperPrime.RootFrame.Exposure
