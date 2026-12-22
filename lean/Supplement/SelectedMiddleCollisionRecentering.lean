module

public import Supplement.SelectedMiddleCollisionMeans
public import Supplement.SelectedMiddleCollisionFree

/-! The sharp physical single-pin estimate on functions centered at the actual fold marginal. -/

@[expose] public section

namespace Sarkozy.RecordInduction.VerifiedFold

open Finset Matrix Sarkozy.PrimeGram Sarkozy.SignedComponents Sarkozy.SignedEstimates
  Sarkozy.Labellings Sarkozy.PartV
open Sarkozy.MiddleRecords (gamma5 a5 b5)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "pF" => (Fintype.card F : ℝ)

/-- Published collision price before adding the multiple-coincidence reserve. -/
noncomputable def singlePrice (q r e : ℝ) :=
  (56119/10000*gamma5 q r + 2*(12*r+q)/((1-q)*(1-2*q))) / (1-e) +
    17*(2*(e/(1-e)) / √(1-e) + (e/(1-e))^2)

private theorem recentered_algebra {mf mg sf sg Ff Gg d t : ℝ}
    (hF : 0 ≤ Ff) (hG : 0 ≤ Gg) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (hmf : |mf| ≤ d*Ff) (hmg : |mg| ≤ d*Gg)
    (hsf : |sf| ≤ (2*t)*Ff) (hsg : |sg| ≤ (2*t)*Gg) :
    |15*mf*mg + mf*sg + sf*mg| ≤ (17*(2*d*t+d^2))*(Ff*Gg) := by
  calc _ ≤ |15*mf*mg| + |mf*sg| + |sf*mg| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))
       _ = 15 * |mf| * |mg| + |mf| * |sg| + |sf| * |mg| := by simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 15)]
       _ ≤ 15*(d*Ff)*(d*Gg) + (d*Ff)*((2*t)*Gg) + ((2*t)*Ff)*(d*Gg) := by gcongr
       _ = (15*d^2+4*d*t)*(Ff*Gg) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg d,mul_nonneg hd ht]) (mul_nonneg hF hG)

theorem collisionSingles_actual_bound (hne : (injLabellings F (foldGraph (Fin 2))).Nonempty)
    (hR : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3) (h19 : 19 ≤ Fintype.card F)
    (f g : (Fin 3 → F) → ℝ) (hf : (m0 hne).weight ⬝ᵥ f = 0) (hg : (m0 hne).weight ⬝ᵥ g = 0) :
    |E2 collisionNoCross f g + E2 collisionFreeCross f g| ≤
      (singlePrice pF⁻¹ (√pF)⁻¹ (e0 pF) * pF⁻¹) *
        (√(mip (m0 hne).weight f f) * √(mip (m0 hne).weight g g)) := by
  let q := pF⁻¹
  let r := (√pF)⁻¹
  let e := e0 pF
  let d := e/(1-e)
  let t := (√(1-e))⁻¹
  let N (u : (Fin 3 → F) → ℝ) := √(Enu (fun x => u x^2))
  let L (u : (Fin 3 → F) → ℝ) := √(mip (m0 hne).weight u u)
  let C := 56119/10000 * gamma5 q r
  let B := 2*(12*r+q)/((1-q)*(1-2*q))
  let P := L f * L g
  have hp : (19:ℝ) ≤ pF := by exact_mod_cast h19
  have he : 0 ≤ e := by
    have h3' : 0 < pF-3 := by linarith
    have h4 : 0 < pF-4 := by linarith
    dsimp [e,e0]; positivity
  have he1 : 0 < 1-e := sub_pos.mpr (PrimeGram.e0_lt_one (F := F) h19)
  have hd : 0 ≤ d := div_nonneg he he1.le
  have ht : 0 ≤ t := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hq5 : q ≤ 1/5 := by dsimp [q]; rw [one_div]; apply inv_anti₀ (by norm_num); linarith
  have h1 : 0 < 1-q := by linarith
  have h2 : 0 < 1-2*q := by linarith
  have hC : 0 ≤ C := by dsimp [C,gamma5,a5,b5]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hP : 0 ≤ P := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hnt (u : (Fin 3 → F) → ℝ) : N u ≤ t*L u := by
    have h := Real.sqrt_le_sqrt (Enu_sq hne hR h3 h19 u)
    rw [Real.sqrt_div (mip_self_nonneg (m0 hne).nonneg u)] at h
    simpa only [N,t,L,div_eq_inv_mul] using h
  have hprod : N f*N g ≤ t^2*P := by
    calc _ ≤ (t*L f)*(t*L g) :=
              mul_le_mul (hnt f) (hnt g) (Real.sqrt_nonneg _) (mul_nonneg ht (Real.sqrt_nonneg _))
         _ = _ := by dsimp [P]; ring
  have hsign (u : (Fin 3 → F) → ℝ) : |signedMean u| ≤ (2*t)*L u :=
    (signedMean_bound hR h19 u).trans ((mul_le_mul_of_nonneg_left (hnt u) (by norm_num : (0:ℝ) ≤ 2)).trans (le_of_eq (by ring)))
  have hleak := recentered_algebra (Real.sqrt_nonneg (mip (m0 hne).weight f f))
    (Real.sqrt_nonneg (mip (m0 hne).weight g g)) hd ht
    (Enu_centred hne hR h3 h19 f hf) (Enu_centred hne hR h3 h19 g hg) (hsign f) (hsign g)
  have hcc := collisionCenteredForm_bound hR h3 h19 f g
  simp only [one_div] at hcc
  rw [div_eq_mul_inv (gamma5 _ _)] at hcc
  change _ ≤ (56119/10000 * (gamma5 q r*q))*(N f*N g) at hcc
  have hff := collisionFreeCross_sharp hR h3 h19 f g
  change _ ≤ (B*q)*(N f*N g) at hff
  have hcp : |collisionCenteredForm f g| ≤ (C*q)*(t^2*P) := by
    rw [show C*q = 56119/10000*(gamma5 q r*q) by dsimp [C]; ring]
    exact hcc.trans (mul_le_mul_of_nonneg_left hprod (by change 0 ≤ 56119/10000*(gamma5 q r*q); rw [←mul_assoc]; exact mul_nonneg hC hq))
  have hfp := hff.trans (mul_le_mul_of_nonneg_left hprod (mul_nonneg hB hq))
  have hlp := mul_le_mul_of_nonneg_right hleak hq
  have ht2 : t^2 = (1-e)⁻¹ := by dsimp [t]; rw [inv_pow,Real.sq_sqrt he1.le]
  rw [collisionNoCross_mean_decomp]
  calc _ ≤ (|collisionCenteredForm f g| +
            |(15*Enu f*Enu g + Enu f*signedMean g + signedMean f*Enu g)/pF|) +
            |E2 collisionFreeCross f g| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))
       _ ≤ (C*q)*(t^2*P) + (17*(2*d*t+d^2))*P*q + (B*q)*(t^2*P) := by
            rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (Fintype.card F) : 0 ≤ pF),div_eq_mul_inv _ pF]
            exact add_le_add (add_le_add hcp hlp) hfp
       _ = _ := by rw [ht2]; change _ = (singlePrice q r e*q)*P
                   unfold singlePrice C B d t; ring

end Sarkozy.RecordInduction.VerifiedFold
