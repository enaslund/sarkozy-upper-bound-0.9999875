module

public import Supplement.SelectedUpperRootHistoricalDegreePerp
public import Supplement.SelectedUpperRootHistoricalDegreeErrors
public import Supplement.SelectedUpperRootHistoricalDegreeSymmetry

/-! A single 36-site physical Gram bound suffices for the published lower
operator bound at each of the three outstanding lower endpoints. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.DegreeBounds
open HistoricalGrid Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralD.Cx Sarkozy.Spectral Sarkozy.Labellings
open scoped InnerProductSpace

variable {p : ℕ} [Fact p.Prime]

private theorem finite_test (i : I) (hp2 : p≠2) (ξ : ZMod p) :
    FiniteTest (fun w => (SpectralC.qform (azero (sgnZ (p:=p) Root.LL22) ξ) w).re) (fun _ => 0)
      (cbar i:ℝ) (tau i:ℝ) (eta i:ℝ) (budget i:ℝ) := by
  intro x
  have hA := normLe_smul (Root.LL22_deltaE (p:=p)) (Characters.chiC p ξ*epsG p)
  have h := normLe_mono hA (show ‖Characters.chiC p ξ*epsG p‖*(10:ℝ)≤10 by
    linarith only [norm_chi_eps_le hp2 ξ]) x x
  change ‖SpectralC.qform (azero (sgnZ (p:=p) Root.LL22) ξ) x‖ ≤ 10*vnorm x*vnorm x at h
  rw [mul_assoc,vnorm_mul_self] at h
  have ha := (abs_le.mp ((Complex.abs_re_le_norm _).trans h)).1
  change -(10*sqn x) ≤ _ at ha
  obtain ⟨_,_,_,_,_,_,_,_,hprice,_⟩ := checked i
  have hh := (Rat.cast_le (K:=ℝ)).mpr hprice
  push_cast at hh
  have hs := mul_le_mul_of_nonneg_right hh (sqn_nonneg x)
  simp only [zero_div,sub_zero]
  linarith only [hs,ha]

theorem lower (i : I) (hp : HistoricalGrid.floor (stage i)≤p) (paid : Paid .layer)
    (hp3 : p%4=3) (W : Target.Weil) (M : Target.MovingRoot) (F : Target.FourCycle)
    (hne : (injLabellings (ZMod p) (physical .layer).G).Nonempty)
    (test : DegreeGram.OneTest (physical .layer) hne (budget i:ℝ)) (v : Space .layer p) :
    -((MidpointBounds.g .layer i:ℝ)*rp p)*‖v‖^2≤⟪v,cutOp (physical .layer) hne v⟫_ℝ := by
  have hp2 : p≠2 := by omega
  obtain ⟨_,_,_,_,_,_,hC,hτ,_,hg⟩ := checked i
  have hC' := (Rat.cast_nonneg (K:=ℝ)).mpr hC
  have hτ' := (Rat.cast_pos (K:=ℝ)).mpr hτ
  have hg' := (Rat.cast_le (K:=ℝ)).mpr hg
  push_cast at hg'
  exact cut_lower_real_of_real (physical .layer) hp2 hne (sgnZ (p:=p) Root.LL22)
    (fun ξ _ => error i hp W hne ξ) (fun ξ _ => norm_error i hp hne ξ)
    (fun _ _ => 0) (fun _=>rfl) (DegreeGram.coupling _ hne hp3 ((DegreeGram.oneTest_iff _ hne hp2).mp test))
    (mean_error i hp paid hp3 W M F hne) (perpendicular i hp paid hp3 W M F hne) hC'
    (perpendicular_price i hp) le_rfl le_rfl le_rfl (by norm_num) (by norm_num) hτ' hτ'
    (fun ξ _=>finite_test i hp2 ξ) (fun ξ _=>finite_test i hp2 ξ) hg' hg' v

end Sarkozy.RecordInduction.UpperPrime.RootFrame.DegreeBounds
