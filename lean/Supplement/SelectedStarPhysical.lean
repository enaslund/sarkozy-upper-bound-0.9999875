module

public import Supplement.SelectedStarUniform

/-! Transfer of the leading three-arm kernel to the actual half marginal, retaining
the order of the error needed at the first selected prime. -/
@[expose] public section
namespace Sarkozy.RecordInduction.VerifiedFold.Leading

open Sarkozy.PrimeGram Sarkozy.MiddleRecords Sarkozy.TraceMixing Sarkozy.SignedEstimates
  Sarkozy.SignedComponents Sarkozy.SignedDecompCrude Sarkozy.MainFinal2 Sarkozy.Labellings
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "pF" => (Fintype.card F : ℝ)
local notation "T" => Fin 3 → F

noncomputable def leadingConst := √(1+tPaper^2+(1-tPaper)^2)

theorem physical_bound (hF : (injLabellings F (foldGraph (Fin 2))).Nonempty)
    (hR : ringChar F ≠ 2) (h3 : Fintype.card F%4=3) (hp : 2^24 ≤ Fintype.card F) (f g : T → ℝ) :
    |E2 (Lt tPaper) f g| ≤ (leadingConst*√(pF⁻¹)+1/100*pF⁻¹)*
      (√(mip (m0 hF).weight f f)*√(mip (m0 hF).weight g g)) := by
  let q := pF⁻¹
  let r := √q
  have hp' : (16777216:ℝ) ≤ pF := by exact_mod_cast hp
  have hp0 : 0 < pF := by linarith
  have hq : 0 ≤ q := inv_nonneg.mpr hp0.le
  have hqr : q ≤ 1/16777216 := by dsimp only [q]; rw [one_div]; exact inv_anti₀ (by norm_num) hp'
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrr : r ≤ 1/4096 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by linarith only [hqr]⟩
  have hc : 0 ≤ leadingConst := Real.sqrt_nonneg _
  have hc2 : leadingConst ≤ 2 := (Real.sqrt_le_iff).mpr (by norm_num [tPaper])
  have hi2 : (pF-2)⁻¹ ≤ 2*q := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    dsimp only [q]
    field_simp
    linarith
  have hg : √(featGammaSq F) ≤ 1+2*q := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by linarith,?_⟩
    have h1 : 1+2*r ≤ 3/2 := by linarith
    have hs := mul_le_mul h1 hi2 (inv_nonneg.mpr (show 0 ≤ pF-2 by linarith)) (by norm_num)
    change 1+(1+2*r)/(pF-2) ≤ (1+2*q)^2
    rw [div_eq_mul_inv]
    nlinarith only [hs,hq,sq_nonneg q]
  have eq : armPrice F tPaper = r*√(featGammaSq F)*leadingConst := by
    have hΓ : 0 ≤ featGammaSq F := by unfold featGammaSq; exact add_nonneg zero_le_one (div_nonneg (by positivity) (by linarith))
    rw [armPrice,Real.sqrt_mul (mul_nonneg hq hΓ),Real.sqrt_mul hq]
    rfl
  have hβ : |-(1+tPaper)/(pF-1)| ≤ 2*q := by
    rw [abs_div,abs_neg,abs_of_nonneg (by norm_num [tPaper]),abs_of_pos (by linarith),div_le_iff₀ (by linarith)]
    dsimp only [q,tPaper]
    field_simp
    linarith
  have hcoeff : armPrice F tPaper+2*|-(1+tPaper)/(pF-1)| *r ≤ (leadingConst+8*q)*r := by
    rw [eq]
    have hga := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg hr) hc
    have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ (by norm_num : (0:ℝ)≤2)) hr
    nlinarith only [hga,hb,mul_le_mul_of_nonneg_right hc2 (mul_nonneg hq hr)]
  let e := e0 pF
  have he : e ≤ 3*q := by simpa only [div_eq_mul_inv] using e0_le3 hp'
  have he0 : 0 < 1-e := by linarith
  have hinv : 1/(1-e) ≤ 1+4*q := by
    rw [div_le_iff₀ he0]
    have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ 1+4*q by linarith)
    nlinarith only [hh,mul_le_mul_of_nonneg_right hqr hq,hq]
  let N (v : T → ℝ) := √(mip (m0 hF).weight v v)
  let U (v : T → ℝ) := √(Enu (fun x => v x^2))
  have hb (v) : U v ≤ (1+4*q)*N v := by
    have hn := mip_self_nonneg (m0 hF).nonneg v
    apply (Real.sqrt_le_left (mul_nonneg (by linarith) (Real.sqrt_nonneg _))).mpr
    have h19 : 19 ≤ Fintype.card F := (by decide : 19 ≤ 2^24).trans hp
    refine (Enu_sq hF hR h3 h19 v).trans ?_
    rw [mul_pow,show (N v)^2 = _ from Real.sq_sqrt hn,div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_right _ hn
    rw [one_div] at hinv
    change (1-e)⁻¹ ≤ _
    nlinarith only [hinv,hq,sq_nonneg q]
  have hN : 0 ≤ N f*N g := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have huv : U f*U g ≤ (1+9*q)*(N f*N g) := by
    have hh := mul_le_mul (hb f) (hb g) (Real.sqrt_nonneg _)
      (mul_nonneg (show 0 ≤ 1+4*q by linarith) (Real.sqrt_nonneg _))
    refine hh.trans ?_
    calc _ = (1+4*q)^2*(N f*N g) := by ring
         _ ≤ _ := by
           apply mul_le_mul_of_nonneg_right _ hN
           nlinarith only [mul_le_mul_of_nonneg_right hqr hq,hq]
  have hco : (leadingConst+8*q)*(1+9*q) ≤ leadingConst+27*q := by
    nlinarith only [mul_le_mul_of_nonneg_right hc2 hq,mul_le_mul_of_nonneg_right hqr hq,hq]
  have hcq : ((leadingConst+8*q)*r)*(1+9*q) ≤ leadingConst*r+1/100*q := by
    nlinarith only [mul_le_mul_of_nonneg_right hco hr,mul_le_mul_of_nonneg_right hrr hq,hq]
  have hraw := uniform_bound hR h3 tPaper f g
  change _ ≤ (armPrice F tPaper+2*|-(1+tPaper)/(pF-1)| *r)*(U f*U g) at hraw
  refine hraw.trans ?_
  have hh := mul_le_mul hcoeff huv (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (mul_nonneg (show 0 ≤ leadingConst+8*q by linarith) hr)
  refine hh.trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right hcq hN

end Sarkozy.RecordInduction.VerifiedFold.Leading
