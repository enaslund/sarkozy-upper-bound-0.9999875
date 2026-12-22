module

public import Supplement.SelectedMiddleCoherentLayerMeanParameters
public import Sarkozy.PositiveRoots.CoherentCoreCharacters

/-! The six scalar characters in the opposite triangle are almost orthogonal
on the auxiliary label. The bound holds for every injective fixed triple. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.MeanFrame
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.Labellings Sarkozy.SpectralC Sarkozy.SpectralD
open Sarkozy.PositiveRoots.CoherentFrame Sarkozy.SpectralC.TwoLabel
open Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles.Star (Index)
open scoped symmDiff

variable {p : ℕ} [Fact p.Prime]

noncomputable def charPrice (p : ℕ) := 1+10*rp p+15*(p:ℝ)⁻¹

theorem opposite_character_frame (w : WeilBound (ZMod p)) (y : Fin 3→ZMod p) (hy : Function.Injective y) (v : Index→ℝ) :
    (fieldLaw p).expect (fun t=>(∑ b,v b*StarMatrix.psi (roots b) t y)^2)≤charPrice p*∑ b,v b^2 := by
  let d := 2*rp p+3*(p:ℝ)⁻¹
  have hdiag (b : Index) : (fieldLaw p).expect (fun t=>StarMatrix.psi (roots b) t y^2)≤1 := by
    apply FiniteLaw.expect_le_const;intro t
    exact (sq_le_one_iff_abs_le_one _).mpr (abs_prod_chiRe_le _ _ _)
  have hoff (a b : Index) (hab : a≠b) :
      |(fieldLaw p).expect (fun t=>StarMatrix.psi (roots a) t y*StarMatrix.psi (roots b) t y)|≤d := by
    let S := roots a
    let T := roots b
    rw [fieldLaw,uniform_psi_pair]
    have h := abs_sum_starKer_mul_le S T y hy.injOn
    have hw := abs_starMean_le w (symmDiff_nonempty.mpr (fun hst=>hab (roots_inj hst))) y hy.injOn
    have hd : ((S ∆ T).card : ℝ)≤3 := by exact_mod_cast (card_le_univ (S ∆ T))
    have hc : ((S ∩ T).card : ℝ)≤3 := by exact_mod_cast (card_le_univ (S ∩ T))
    have hr := rp_nonneg (p:=p)
    have hq : 0≤(p:ℝ)⁻¹ := by positivity
    change _≤2*rp p+3*(p:ℝ)⁻¹
    nlinarith only [h,hw,mul_nonneg (sub_nonneg.mpr hd) hr,mul_nonneg (sub_nonneg.mpr hc) hq]
  have gram := finiteFrame_gram_bound (fieldLaw p) (fun (a : Index) t=>StarMatrix.psi (roots a) t y)
    (show 0≤d from add_nonneg (mul_nonneg (by norm_num) (rp_nonneg (p:=p))) (by positivity)) hdiag hoff
  have frame := finiteFrame_synthesis (fieldLaw p) _ gram v
  rw [size_six] at frame
  convert frame using 1
  unfold charPrice d
  push_cast;ring

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.MeanFrame
