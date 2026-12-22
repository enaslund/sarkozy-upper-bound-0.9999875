module

public import Supplement.SelectedFoldComponentForm

/-! Centered norm of a raw component with the physical inputs, using the
separate star arms and the actual support of the removed query. -/
@[expose] public section
namespace Sarkozy.RecordInduction.VerifiedFold.Component
open Finset Matrix Sarkozy.PrimeGram Sarkozy.SignedComponents Sarkozy.SignedEstimates
  Sarkozy.SignedDecomp Sarkozy.SignedDecompCrude Sarkozy.Labellings Sarkozy.MiddleRecords
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "pF" => (Fintype.card F : ℝ)

omit [DecidableEq F] in
private theorem gamma_upper (hp : 16777216 ≤ pF) : gammaW (F := F) ≤ 101/100 := by
  have h := GammaA_le (n := pF) (X := 16777216) (s := 4096) (by norm_num) (by exact_mod_cast hp)
    (by norm_num) (by norm_num)
  have hg := gammaW_le (F := F) (by linarith)
  rw [one_div,Real.sqrt_inv] at hg
  have hcast := (Rat.cast_le (K := ℝ)).2 (by decide +kernel : gamQ 16777216 4096 ≤ 101/100)
  push_cast at hcast
  exact hg.trans (h.trans hcast)

theorem raw_bound (hF : (injLabellings F (foldGraph (Fin 2))).Nonempty)
    (hR : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3) (h24 : 2^24 ≤ Fintype.card F)
    {t u v : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (f g : (Fin 3 → F) → ℝ) (hf : (m0 hF).weight ⬝ᵥ f = 0) (hg : (m0 hF).weight ⬝ᵥ g = 0) :
    |E2 (Vk t u v) f g| ≤ (181/100*(√pF)⁻¹+20*pF⁻¹) *
      (√(mip (m0 hF).weight f f)*√(mip (m0 hF).weight g g)) := by
  let m := (m0 hF).weight
  let q := pF⁻¹
  let r := (√pF)⁻¹
  let e := SignedEstimates.e0 pF
  let N (z : (Fin 3 → F) → ℝ) := √(mip m z z)
  have hN (z) : 0 ≤ N z := Real.sqrt_nonneg _
  have h19 : 19 ≤ Fintype.card F := (by decide : 19 ≤ 2^24).trans h24
  have hp : 16777216 ≤ pF := by exact_mod_cast h24
  have hp0 : 0 < pF := by linarith
  have hq : 0 < q := inv_pos.mpr hp0
  have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hp0)
  have he0 : 0 ≤ e := SignedDecompCrude.e0_nonneg' hp
  have hq1 : q ≤ 1/1000 := by dsimp [q]; rw [one_div]; apply inv_anti₀ (by norm_num); linarith
  have he : e ≤ 1/1000 := (SignedDecompCrude.e0_le3 hp).trans (by rw [div_le_iff₀ hp0]; linarith)
  have hinv : 1/(1-e) ≤ 101/100 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hnu (z : (Fin 3 → F) → ℝ) : √(Enu (fun x => z x^2)) ≤ (101/100)*N z := by
    have hz : 0 ≤ mip m z z := mip_self_nonneg (m0 hF).nonneg _
    apply (Real.sqrt_le_left (mul_nonneg (by norm_num) (hN z))).mpr
    have h := Enu_sq hF hR h3 h19 z
    change _ ≤ mip m z z / (1-e) at h
    refine h.trans ?_
    rw [mul_pow,show (N z)^2 = mip m z z from Real.sq_sqrt hz,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right ((show (1-e)⁻¹ ≤ 101/100 by simpa only [one_div] using hinv).trans
      (by norm_num)) hz
  have hdiv (z : (Fin 3 → F) → ℝ) : N (divG hF z) ≤ (101/100)*N z := by
    have h := Real.sqrt_le_sqrt (norm_divG hF hR h3 h19 z)
    change _ ≤ √((1/(1-e))^2 * mip m z z) at h
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (div_nonneg zero_le_one (by linarith) : 0 ≤ 1/(1-e))] at h
    exact h.trans (mul_le_mul_of_nonneg_right hinv (hN z))
  have huv1 : |u*v| ≤ 1 := (abs_mul u v).trans_le ((mul_le_mul hu hv (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hcoef : |1+((1-t)-u*v)*q| ≤ 3 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp huv1
    exact abs_le.mpr ⟨by nlinarith [mul_nonneg hq.le (show 0 ≤ (1-t)-u*v+1 by linarith)],
      by nlinarith [mul_nonneg hq.le (show 0 ≤ 2-((1-t)-u*v) by linarith)]⟩
  have hconst : |(1+((1-t)-u*v)*q)*(Enu f*Enu g)| ≤ 3*q*(N f*N g) := by
    have hkk : 0 ≤ e/(1-e) := div_nonneg he0 (by linarith)
    have hC := mul_le_mul (Enu_centred hF hR h3 h19 f hf) (Enu_centred hF hR h3 h19 g hg)
      (abs_nonneg _) (mul_nonneg hkk (hN _))
    have hcg := (div_le_iff₀ hq).mp (cg_le hp)
    change cgC e ≤ 1/1000*q at hcg
    rw [abs_mul,abs_mul]
    have hc : |Enu f| * |Enu g| ≤ q*(N f*N g) := by
      refine hC.trans ?_
      change e/(1-e)*N f*(e/(1-e)*N g) ≤ _
      rw [show e/(1-e)*N f*(e/(1-e)*N g) = cgC e*(N f*N g) by unfold cgC; ring]
      exact mul_le_mul_of_nonneg_right (hcg.trans (by linarith)) (mul_nonneg (hN _) (hN _))
    exact (mul_le_mul hcoef hc (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)).trans_eq (by ring)
  have hstar : |starForm m (leftArm t) (rightArm u v) (divG hF f) (divG hF g)| ≤
      181/100*r*(N f*N g) := by
    have h1 : (1-t)^2 ≤ 1 := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht')]
    have ha : ∑ i, (leftArm t i)^2 ≤ 3 := by simp [leftArm,Fin.sum_univ_three]; linarith
    have hh (z : ℝ) (hz : |z| ≤ 1) : z^2 ≤ 1 := by
      simpa only [one_pow] using sq_le_sq' (abs_le.mp hz).1 (abs_le.mp hz).2
    have hb : ∑ i, (rightArm u v i)^2 ≤ 3 := by
      simp only [Fin.sum_univ_three,rightArm,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
      change v^2+u^2+(u*v)^2 ≤ 3
      linarith [hh u hu,hh v hv,hh (u*v) huv1]
    have hG0 := gammaW_nonneg (F := F) (by linarith : 7 ≤ pF)
    have h := star_bound hG0 ha hb (frame_analysis hF hR h3 h19 (divG hF f)) (frame_analysis hF hR h3 h19 (divG hF g))
    have hs3 : √(3:ℝ) ≤ 7/4 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    have hG := mul_le_mul hs3 (gamma_upper hp) hG0 (by norm_num)
    have hNN := mul_le_mul (hdiv f) (hdiv g) (hN _) (mul_nonneg (by norm_num) (hN _))
    have hraw := mul_le_mul (mul_le_mul_of_nonneg_right hG hr.le) hNN
      (mul_nonneg (hN _) (hN _)) (mul_nonneg (by norm_num) hr.le)
    refine h.trans (hraw.trans ?_)
    nlinarith only [mul_nonneg hr.le (mul_nonneg (hN f) (hN g))]
  have Z : 6/((1-q)*(1-2*q)) ≤ 7 := by
    rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]
    nlinarith [sq_nonneg q]
  have hraw := nonstar_bound hR h3 h19 ht ht' hu hv f g
  have hrr := removed_bound hR h19 ht ht' hu hv f g
  let V := √(Enu (fun x => f x^2))*√(Enu (fun x => g x^2))
  have hV : 0 ≤ V := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hns := hraw.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right Z hq.le) hV)
  have hNN := mul_le_mul (hnu f) (hnu g) (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (hN _))
  change V ≤ _ at hNN
  rw [individual_form hF hR h3 h19]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) (le_refl _)).trans ?_)
  refine (add_le_add (add_le_add ((abs_add_le _ _).trans (add_le_add hconst hstar)) hns) hrr).trans ?_
  change 3*q*(N f*N g) + 181/100*r*(N f*N g) + 7*q*V + 8*q*V ≤ (181/100*r+20*q)*(N f*N g)
  nlinarith only [mul_le_mul_of_nonneg_left hNN hq.le,mul_nonneg hq.le (mul_nonneg (hN f) (hN g))]

end Sarkozy.RecordInduction.VerifiedFold.Component
