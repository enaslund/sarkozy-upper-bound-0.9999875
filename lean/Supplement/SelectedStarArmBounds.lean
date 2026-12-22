module

public import Supplement.SelectedStarProjection

/-! The compressed skew part and the orthogonal part of the physical leading star. -/
@[expose] public section
namespace Sarkozy.RecordInduction.VerifiedFold.Leading

open Finset Sarkozy.PrimeGram Sarkozy.MiddleRecords Sarkozy.TraceMixing
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "pF" => (Fintype.card F : ℝ)
local notation "H" => F → F → F → ℝ

noncomputable def arm (t : ℝ) (h : F → ℝ) : H := fun _ a b => Atop t h a b
noncomputable def armPrice (F : Type) [Fintype F] (t : ℝ) :=
  √((Fintype.card F : ℝ)⁻¹*featGammaSq F*(1+t^2+(1-t)^2))

omit [Field F] [DecidableEq F] in
theorem fSize_nn (h : F → ℝ) : 0 ≤ fSize h := Real.sqrt_nonneg _

omit [Field F] [DecidableEq F] in
theorem fSize_sq (h : F → ℝ) : fSize h^2 = ∑ s,h s^2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

omit [DecidableEq F] in
theorem cen_size (h : F → ℝ) : fSize (cen h) ≤ fSize h := by
  apply (sq_le_sq₀ (fSize_nn _) (fSize_nn _)).mp
  rw [fSize_sq,fSize_sq]
  let m := pF⁻¹*∑ s,h s
  have hzero := sum_cen h
  have he : (∑ s,h s^2) = (∑ s,cen h s^2)+2*m*(∑ s,cen h s)+(∑ _s : F,m^2) := by
    rw [mul_sum,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl; intro i _
    change h i^2 = (h i-m)^2+2*m*(h i-m)+m^2
    ring
  rw [hzero,mul_zero,add_zero] at he
  linarith only [he,sum_nonneg (s:=univ) (fun (_ : F) _ => sq_nonneg m)]

theorem arm_size (hR : ringChar F ≠ 2) (h3 : Fintype.card F%4=3) (t : ℝ) (h : F → ℝ) :
    hSize (arm t h) ≤ armPrice F t*hSize (lift₀ h) := by
  have hD := (fibreSize_pos hR).le
  have hΓ : 0 ≤ featGammaSq F := by
    have hh := three_le_card_of_char_ne_two hR
    unfold featGammaSq
    exact add_nonneg zero_le_one (div_nonneg (by positivity) (by linarith))
  have hc : 0 ≤ pF⁻¹*featGammaSq F*(1+t^2+(1-t)^2) := by positivity
  have hs := norm_arm_sq hR h3 t (cen h) (sum_cen h)
  have eq : hIP (arm t h) (arm t h) = hfSum (fun _ a b => Atop t (cen h) a b^2) := by
    apply hf_congr; intro s a b hp
    rw [centred_arm hR t h hp.2.1]
    simp only [arm,sq]
  apply (sq_le_sq₀ (hSize_nn _) (mul_nonneg (show 0 ≤ armPrice F t from Real.sqrt_nonneg _) (hSize_nn _))).mp
  rw [hSize_sq,eq,lift_size hR,mul_pow,mul_pow,armPrice,Real.sq_sqrt hc,Real.sq_sqrt hD]
  have hz := (sq_le_sq₀ (fSize_nn _) (fSize_nn _)).mpr (cen_size h)
  rw [fSize_sq] at hz
  calc _ ≤ _ := hs
       _ ≤ _ := by
         calc _ = fibreSize F*(pF⁻¹*featGammaSq F*(1+t^2+(1-t)^2))*(∑ i,cen h i^2) := by ring
              _ ≤ fibreSize F*(pF⁻¹*featGammaSq F*(1+t^2+(1-t)^2))*fSize h^2 :=
                mul_le_mul_of_nonneg_left hz (mul_nonneg hD hc)
              _ = _ := by ring

omit [Field F] [DecidableEq F] in
private theorem pair_cs (f g : F → ℝ) : |∑ i,f i*g i| ≤ fSize f*fSize g := by
  rw [fSize,fSize,←Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)]
  exact Real.abs_le_sqrt (sum_mul_sq_le_sq_mul_sq univ f g)

private theorem paley_inner (hR : ringChar F ≠ 2) (f g : F → ℝ) :
    |∑ i,f i*paleyOp (cen g) i| ≤ √(pF⁻¹)*(fSize f*fSize g) := by
  have hh : fSize (paleyOp (cen g)) = √(pF⁻¹)*fSize (cen g) := by
    unfold fSize
    rw [TraceMixing.sum_paleyOp_sq hR _ (sum_cen g),Real.sqrt_mul (by positivity)]
  calc _ ≤ fSize f*fSize (paleyOp (cen g)) := pair_cs _ _
       _ ≤ _ := by
         rw [hh,mul_left_comm]
         exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (cen_size g) (Real.sqrt_nonneg _))
           (Real.sqrt_nonneg _)

theorem compressed_skew (hR : ringChar F ≠ 2) (h3 : Fintype.card F%4=3) (t : ℝ) (f g : F → ℝ) :
    |hIP (lift₀ f) (arm t g)-hIP (lift₀ g) (arm t f)| ≤
      (2*|-(1+t)/(pF-1)| *√(pF⁻¹))*(hSize (lift₀ f)*hSize (lift₀ g)) := by
  let α := -t/(pF-1)+1/((pF-1)*(pF-2))+2*(1-t)/(pF*(pF-1)*(pF-2))
  let β := -(1+t)/(pF-1)
  have expr (u v : F → ℝ) : hIP (lift₀ u) (arm t v) =
      fibreSize F*(α*(∑ s,u s*cen v s)+β*(∑ s,u s*paleyOp (cen v) s)) := by
    calc _ = hfSum (fun s a b => u s*Atop t (cen v) a b) := by
           apply hf_congr; intro s a b hp
           rw [centred_arm hR t v hp.2.1]; rfl
         _ = _ := by
           rw [compressed_arm hR h3 _ _ _ (sum_cen _)]
           congr 1
           rw [mul_sum,mul_sum,←sum_add_distrib]
           apply sum_congr rfl; intro i _
           dsimp only [α,β]
           ring
  have sym : (∑ s,f s*cen g s) = ∑ s,g s*cen f s := by
    simp only [cen,mul_sub,sum_sub_distrib,←sum_mul]
    have e : (∑ s,f s*g s) = ∑ s,g s*f s := sum_congr rfl fun _ _ => mul_comm _ _
    rw [e]; ring
  rw [expr,expr,sym]
  have hD := (fibreSize_pos hR).le
  let a := ∑ s,f s*paleyOp (cen g) s
  let b := ∑ s,g s*paleyOp (cen f) s
  have he : fibreSize F*(α*(∑ s,g s*cen f s)+β*a)-fibreSize F*(α*(∑ s,g s*cen f s)+β*b) =
      fibreSize F*β*(a-b) := by ring
  rw [he,abs_mul,abs_mul,abs_of_nonneg hD]
  have h := add_le_add (paley_inner hR f g) (paley_inner hR g f)
  have h' : |a-b| ≤ 2*√(pF⁻¹)*(fSize f*fSize g) := (abs_sub _ _).trans (h.trans_eq (by ring))
  have hlast := mul_le_mul_of_nonneg_left h' (mul_nonneg hD (abs_nonneg β))
  rw [lift_size hR,lift_size hR]
  convert hlast using 1
  dsimp only [β]
  linear_combination (2*|-(1+t)/(pF-1)| *√(pF⁻¹)*fSize f*fSize g) * Real.sq_sqrt hD

end Sarkozy.RecordInduction.VerifiedFold.Leading
