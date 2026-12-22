module

public import Supplement.SelectedSignedSkewNonstar
public import Supplement.SelectedSignedNormalization

/-! Removing the physical skew comparison reduces it to the pure three-arm
star. The nonstars, the removed query and the normalization are priced here. -/
@[expose] public section
namespace Sarkozy.RecordInduction.VerifiedFold.Skew

open Finset Matrix Sarkozy.PrimeGram Sarkozy.SignedComponents Sarkozy.SignedEstimates
  Sarkozy.SignedDecompCrude Sarkozy.MiddleRecords Sarkozy.SignedDecomp Sarkozy.Labellings
  Sarkozy.MainFinal2 Sarkozy.PartV

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "pF" => (Fintype.card F : ℝ)
local notation "T" => Fin 3 → F

private theorem phi_identity (h3 : Fintype.card F%4=3) (t : ℝ) (x y : T) :
    (signedV t x y-signedV t y x)/2 =
      Lt t x y+(Kt t x y-Kt t y x)-(Krq t x y-Krq t y x)/2 := by
  have h := Symmetric.raw_difference t x y
  have h' := Symmetric.raw_difference t y x
  have swap : Psi0 x y+Crem x y = Psi0 y x+Crem y x := by
    unfold Psi0 Crem PrimeGram.chA PrimeGram.chB
    ring
  have ha := congrFun (congrFun (mirror_d_skew (F:=F) h3 t) x) y
  change (PhiT t x y-PhiT t y x)/2 = Lt t x y+Kt t x y-Kt t y x at ha
  linarith

theorem physical_skew (h3 : Fintype.card F%4=3) (t : ℝ) (f g : T → ℝ) :
    (E2 (signedV t) f g-E2 (signedV t) g f)/2 =
      E2 (Lt t) f g+E2 (fun x y => Kt t x y-Kt t y x) f g-
        (E2 (Krq t) f g-E2 (Krq t) g f)/2 := by
  rw [Symmetric.transpose_form (signedV t) f g,Symmetric.transpose_form (Krq t) f g]
  unfold E2
  simp only [←sum_sub_distrib,←sum_add_distrib,sum_div]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _
  linear_combination (hfI x*hfI y*f x*g y/Hcard (F := F)^2) * phi_identity h3 t x y

theorem of_star (hF : (injLabellings F (foldGraph (Fin 2))).Nonempty)
    (hR : ringChar F ≠ 2) (h3 : Fintype.card F%4=3) (hp : 2^24 ≤ Fintype.card F)
    (P : Matrix T T ℝ) (recp : RecordForm hF P tPaper (14/25))
    (f g : T → ℝ) (hf : (m0 hF).weight ⬝ᵥ f=0) (hg : (m0 hF).weight ⬝ᵥ g=0)
    {s : ℝ} (star : |E2 (Lt tPaper) f g| ≤ s*(√(mip (m0 hF).weight f f)*√(mip (m0 hF).weight g g))) :
    |(f ⬝ᵥ (P *ᵥ g) - g ⬝ᵥ (P *ᵥ f))/2| ≤ (s+473/100*pF⁻¹)*
      (√(mip (m0 hF).weight f f)*√(mip (m0 hF).weight g g)) := by
  let q := pF⁻¹
  let e := e0 pF
  let N (v : T → ℝ) := √(mip (m0 hF).weight v v)
  let U (v : T → ℝ) := √(Enu (fun x => v x^2))
  have hp' : (16777216:ℝ) ≤ pF := by exact_mod_cast hp
  have h19 : 19 ≤ Fintype.card F := (by decide : 19 ≤ 2^24).trans hp
  have hq0 : 0 ≤ q := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hq : q ≤ 1/1000000 := by dsimp [q]; rw [one_div]; apply inv_anti₀ (by norm_num); linarith
  have he : e ≤ 1/1000000 := (e0_le3 hp').trans (by rw [div_le_iff₀ (by linarith)]; linarith)
  have hinv : 1/(1-e) ≤ 10001/10000 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hb (v) : U v ≤ 10001/10000*N v := by
    have hN := mip_self_nonneg (m0 hF).nonneg v
    apply (Real.sqrt_le_left (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).mpr
    refine (Enu_sq hF hR h3 h19 v).trans ?_
    change mip (m0 hF).weight v v/(1-e) ≤ _
    rw [mul_pow,show (N v)^2 = _ from Real.sq_sqrt hN,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (by rw [one_div] at hinv; linarith) hN
  have hv := mul_le_mul (hb f) (hb g) (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have hmul : q*(U f*U g) ≤ (10001/10000)^2*(q*(N f*N g)) := by
    convert mul_le_mul_of_nonneg_left hv hq0 using 1; ring
  have hz : 2*√(1+(1-tPaper)^2)/((1-q)*(1-2*q)) ≤ 2497/1000 := by
    have hroot : √(1+(1-tPaper)^2) ≤ 1248/1000 := (Real.sqrt_le_iff).mpr (by norm_num [tPaper])
    rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]
    nlinarith [sq_nonneg q]
  have hs := skew_nonstar hR h3 h19 tPaper f g
  change _ ≤ _*q*(U f*U g) at hs
  have hsk := hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz hq0)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  have hr := Pinned.signed_removed_sharp hR h3 hp f g
  have hr' := Pinned.signed_removed_sharp hR h3 hp g f
  change _ ≤ 5/3*q*(U f*U g) at hr
  change _ ≤ 5/3*q*(U g*U f) at hr'
  rw [mul_comm (U g)] at hr'
  have h1 := recp f g hf hg
  have h2 := recp g f hg hf
  rw [mul_comm (√(mip (m0 hF).weight g g))] at h2
  change _ ≤ 14/25*q*(N f*N g) at h1 h2
  have hid := physical_skew h3 tPaper f g
  have hn : 0 ≤ q*(N f*N g) := mul_nonneg hq0 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  change _ ≤ s*(N f*N g) at star
  change _ ≤ (s+473/100*q)*(N f*N g)
  rw [abs_le]
  constructor <;> linarith only [hid,hmul,hn,(abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp h2).1,(abs_le.mp h2).2,
    (abs_le.mp star).1,(abs_le.mp star).2,(abs_le.mp hsk).1,(abs_le.mp hsk).2,
    (abs_le.mp hr).1,(abs_le.mp hr).2,(abs_le.mp hr').1,(abs_le.mp hr').2]

end Sarkozy.RecordInduction.VerifiedFold.Skew
