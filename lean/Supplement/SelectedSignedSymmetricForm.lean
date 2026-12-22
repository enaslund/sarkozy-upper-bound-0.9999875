module

public import Supplement.SelectedSignedSymmetric
public import Supplement.SelectedSignedNormalization

/-! Symmetric signed prime difference after transporting the three raw
kernels and accounting for both changes of normalization. -/
@[expose] public section
namespace Sarkozy.RecordInduction.VerifiedFold.Symmetric

open Finset Matrix Sarkozy.PrimeGram Sarkozy.SignedComponents Sarkozy.SignedEstimates
  Sarkozy.SignedDecompCrude Sarkozy.MiddleRecords Sarkozy.SignedDecomp Sarkozy.Labellings
  Sarkozy.MainFinal2 Sarkozy.PartV
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "pF" => (Fintype.card F : ℝ)

private theorem projected_sum (hF : (injLabellings F (foldGraph (Fin 2))).Nonempty)
    (hR : ringChar F ≠ 2) (h3 : Fintype.card F%4=3) (hp : 2^24 ≤ Fintype.card F)
    (f g : (Fin 3 → F) → ℝ) :
    |E2 (kSym (PhiT tPaper)) f g| +
      (|E2 (Krq tPaper) f g| + |E2 (Krq tPaper) g f|)/2 ≤
      (4911/1000)*pF⁻¹*(√(mip (m0 hF).weight f f)*√(mip (m0 hF).weight g g)) := by
  let q := pF⁻¹
  let e := e0 pF
  let N (v : (Fin 3 → F) → ℝ) := √(mip (m0 hF).weight v v)
  let U (v : (Fin 3 → F) → ℝ) := √(Enu (fun x => v x^2))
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
  have hz : 2*(1+tPaper^2+(1-tPaper)^2)/((1-q)*(1-2*q)) ≤ 3243/1000 := by
    rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]
    norm_num [tPaper]
    nlinarith [sq_nonneg q]
  have hv := mul_le_mul (hb f) (hb g) (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have hmul : q*(U f*U g) ≤ (10001/10000)^2*(q*(N f*N g)) := by
    convert mul_le_mul_of_nonneg_left hv hq0 using 1; ring
  have hs := symmetric_phi hR h3 h19 tPaper f g
  change _ ≤ _*q*(U f*U g) at hs
  have hsq := hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz hq0)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  have hr := Pinned.signed_removed_sharp hR h3 hp f g
  have hr' := Pinned.signed_removed_sharp hR h3 hp g f
  change _ ≤ 5/3*q*(U f*U g) at hr
  change _ ≤ 5/3*q*(U g*U f) at hr'
  rw [mul_comm (U g)] at hr'
  change _ ≤ 4911/1000*q*(N f*N g)
  have hn := mul_nonneg hq0 (mul_nonneg (Real.sqrt_nonneg (mip (m0 hF).weight f f)) (Real.sqrt_nonneg (mip (m0 hF).weight g g)))
  change 0 ≤ q*(N f*N g) at hn
  linarith only [hsq,hr,hr',hmul,hn]

theorem comparison_form (hF : (injLabellings F (foldGraph (Fin 2))).Nonempty)
    (hR : ringChar F ≠ 2) (h3 : Fintype.card F%4=3) (hp : 2^24 ≤ Fintype.card F)
    (P : Matrix (Fin 3 → F) (Fin 3 → F) ℝ) {ccol : ℝ}
    (record : RecordForm hF P tPaper (14/25)) (col : CollisionBound hF ccol)
    (f g : (Fin 3 → F) → ℝ) (hf : (m0 hF).weight ⬝ᵥ f = 0) (hg : (m0 hF).weight ⬝ᵥ g = 0)
    (href : |f ⬝ᵥ (C0 hF *ᵥ g)| ≤ 1/2000*(√(mip (m0 hF).weight f f)*√(mip (m0 hF).weight g g))) :
    |(f ⬝ᵥ (P *ᵥ g)+g ⬝ᵥ (P *ᵥ f))/2 - f ⬝ᵥ (C0 hF *ᵥ g)| ≤
      (ccol+548/100)*pF⁻¹*(√(mip (m0 hF).weight f f)*√(mip (m0 hF).weight g g)) := by
  let N := √(mip (m0 hF).weight f f)*√(mip (m0 hF).weight g g)
  let q := pF⁻¹
  have h19 : 19 ≤ Fintype.card F := (by decide : 19 ≤ 2^24).trans hp
  have hp' : (16777216:ℝ) ≤ pF := by exact_mod_cast hp
  have hq : 0 < q := inv_pos.mpr (by linarith)
  have hq' : q ≤ 1/1000 := by dsimp [q]; rw [one_div]; apply inv_anti₀ (by norm_num); linarith
  obtain ⟨hz₁,hz₂⟩ := z0_bounds hF hR h3 h19
  have hz : 0 < z0 (F := F) := by change 1-14*q ≤ _ at hz₁; linarith
  have hold : E2 Psi0 f g = z0 (F := F)*(f ⬝ᵥ (C0 hF *ᵥ g)) := by
    rw [dot_C0 hF hR h19,←mul_assoc,mul_inv_cancel₀ hz.ne',one_mul]
  have hdiff : |E2 Psi0 f g-f ⬝ᵥ (C0 hF *ᵥ g)| ≤ (7/1000)*q*N := by
    rw [hold,←sub_one_mul,abs_mul,abs_of_nonpos (sub_nonpos.mpr hz₂)]
    have h := mul_le_mul (show -(z0 (F := F)-1) ≤ 14*q by change 1-14*q ≤ _ at hz₁; linarith)
      href (abs_nonneg _) (by positivity)
    change _ ≤ 14*q*(1/2000*N) at h
    linarith only [h]
  have hr := record f g hf hg
  have hr' := record g f hg hf
  rw [mul_comm (√(mip (m0 hF).weight g g))] at hr'
  have hc := col f g hf hg
  have hpr := projected_sum hF hR h3 hp f g
  have hid := physical_difference tPaper f g
  have hN : 0 ≤ q*N := mul_nonneg hq.le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  change _ ≤ (ccol+548/100)*q*N
  change _ ≤ 14/25*q*N at hr hr'
  change _ ≤ ccol*q*N at hc
  change _ ≤ 4911/1000*q*N at hpr
  rw [abs_le]
  constructor <;> linarith only [hid,hN, (abs_le.mp hr).1,(abs_le.mp hr).2,(abs_le.mp hr').1,(abs_le.mp hr').2,
    (abs_le.mp hdiff).1,(abs_le.mp hdiff).2,(abs_le.mp hc).1,(abs_le.mp hc).2,hpr,
    neg_abs_le (E2 (kSym (PhiT tPaper)) f g),le_abs_self (E2 (kSym (PhiT tPaper)) f g),
    neg_abs_le (E2 (Krq tPaper) f g),le_abs_self (E2 (Krq tPaper) f g),
    neg_abs_le (E2 (Krq tPaper) g f),le_abs_self (E2 (Krq tPaper) g f)]

end Sarkozy.RecordInduction.VerifiedFold.Symmetric
