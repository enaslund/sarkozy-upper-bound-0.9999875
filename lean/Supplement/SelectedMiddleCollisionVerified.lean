module

public import Supplement.SelectedMiddleCollisionRecentering

/-! The F21 single-pin input, discharged for every selected prime using its actual fold law. -/

@[expose] public section

namespace Sarkozy.RecordInduction.VerifiedFold

open Sarkozy.PartV Sarkozy.PrimeGram Sarkozy.SignedComponents Sarkozy.SignedEstimates Sarkozy.SignedDecomp
open Sarkozy.MiddleRecords (gamma5 a5 b5 cColS eZero)

private theorem singlePrice_mono {x y t T e E : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 1/1000) (ht : 0 ≤ t) (htT : t ≤ T)
    (he : 0 ≤ e) (heE : e ≤ E) (hE : E ≤ 1/1000) :
    singlePrice x t e ≤ singlePrice y T E := by
  have h1 : 0 < 1-x := by linarith
  have h2 : 0 < 1-2*x := by linarith
  have H1 : 0 < 1-y := by linarith
  have H2 : 0 < 1-2*y := by linarith
  have h3 : 0 < 1-e := by linarith
  have H3 : 0 < 1-E := by linarith
  have hy0 := hx.trans hxy
  have hT := ht.trans htT
  have hEE := he.trans heE
  unfold singlePrice gamma5 a5 b5
  gcongr

private theorem selected_single_price {i : Fin 33} {p : ℕ} (hX : pieceStart i ≤ p) :
    singlePrice (p : ℝ)⁻¹ (√(p : ℝ))⁻¹ (e0 p) * (p : ℝ)⁻¹ ≤
      collisionPrice i * (p : ℝ)⁻¹ - 288 / ((p:ℝ)*(p-1)) / (1-e0 p) := by
  let X : ℝ := pieceStart i
  let x := (p:ℝ)⁻¹
  let y := X⁻¹
  let t := (√(p:ℝ))⁻¹
  let T := (r i : ℝ)
  let e := e0 p
  let E := e0 X
  have hXi : 2^24 ≤ pieceStart i := (table_check i).1
  have hXT : (2:ℝ)^24 ≤ X := by dsimp [X]; exact_mod_cast hXi
  have hXP : X ≤ (p : ℝ) := by dsimp [X]; exact_mod_cast hX
  have hX5 : 5 ≤ X := by linarith
  have hP5 : (5:ℝ) ≤ p := by linarith
  have hY : (q i : ℝ) = y := by unfold q y X; push_cast; rw [one_div]
  have hx : 0 < x := by dsimp [x]; exact inv_pos.mpr (by linarith)
  have hy : 0 < y := by dsimp [y]; exact inv_pos.mpr (by linarith)
  have hxy : x ≤ y := inv_anti₀ (by linarith : 0 < X) hXP
  have hy1000 : y ≤ 1/1000 := by dsimp [y]; rw [one_div]; apply inv_anti₀ (by norm_num); linarith
  have hT : 0 < (↑(pieceStart i).sqrt : ℝ) := Nat.cast_pos.mpr (Nat.sqrt_pos.mpr (by omega))
  have ht : 0 < t := by dsimp [t]; positivity
  have htT : t ≤ T := by
    have hs : (↑(pieceStart i).sqrt : ℝ)^2 ≤ (p : ℝ) := by
      exact_mod_cast (Nat.sqrt_le' (pieceStart i)).trans hX
    unfold t T r
    push_cast
    rw [one_div]
    apply inv_anti₀ hT
    exact (Real.le_sqrt hT.le (Nat.cast_nonneg p)).mpr hs
  have he : 0 ≤ e := by
    dsimp [e,e0]
    have h3 : 0 < (p:ℝ)-3 := by linarith
    have h4 : 0 < (p:ℝ)-4 := by linarith
    positivity
  have heE : e ≤ E := e0_le hX5 hXP
  have hE : E ≤ 1/1000 := e0_lt hXT
  have hEy : eZero y = E := eZero_inv hX5
  have hs := singlePrice_mono hx.le hxy hy1000 ht.le htT he heE hE
  have h1 : 0 < 1-x := by linarith
  have H1 : 0 < 1-y := by linarith
  have h2 : 0 < 1-e := by linarith
  have H2 : 0 < 1-E := by linarith
  have hOv : 288*x/(1-x)/(1-e) ≤ 288*y/(1-y)/(1-E) := by gcongr
  have hprice : collisionPrice i = singlePrice y T E + 288*y/(1-y)/(1-E) := by
    unfold collisionPrice
    rw [hY,cColS,hEy]
    change _ = singlePrice y (r i) E + _
    unfold singlePrice gamma5 a5 b5
    rw [div_pow]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hident : 288 / ((p:ℝ)*(p-1)) / (1-e) = (288*x/(1-x)/(1-e))*x := by
    have hp : (p:ℝ) ≠ 0 := by linarith
    have hp1 : (p:ℝ)-1 ≠ 0 := by linarith
    have hxx : 1-(p:ℝ)⁻¹ ≠ 0 := h1.ne'
    dsimp [x]
    field_simp
  change singlePrice x t e*x ≤ collisionPrice i*x - 288 / ((p:ℝ)*(p-1))/(1-e)
  rw [hprice,hident]
  have hh := mul_le_mul_of_nonneg_right (add_le_add hs hOv) hx.le
  linarith

/-- The published F21 single-pin estimate holds on every selected prime. -/
theorem selected_singlePin (i : Fin 33) : SinglePinEstimate i := by
  intro p _ h3 hX _ hne f g hf hg
  have hXi : 2^24 ≤ pieceStart i := (table_check i).1
  have hR : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have h3' : Fintype.card (ZMod p) % 4 = 3 := by rwa [ZMod.card]
  have h19 : 19 ≤ Fintype.card (ZMod p) := by rw [ZMod.card]; omega
  have h := collisionSingles_actual_bound hne hR h3' h19 f g hf hg
  rw [ZMod.card] at h
  exact h.trans (mul_le_mul_of_nonneg_right (selected_single_price hX)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

theorem selected_sharpCollision (i : Fin 33) : SharpCollisionEstimate i :=
  collision_of_singlePin (selected_singlePin i)

end Sarkozy.RecordInduction.VerifiedFold

namespace Sarkozy.RecordInduction.Selected

/-- The remaining physical input families after proving the F21 operator on every selected prime. -/
structure RootUpperOperatorInputs : Prop where
  middleRootPrime : MiddleRoot.PrimeEstimates
  upperBands : UpperPrime.ActiveBandPrimeInputs

theorem RootUpperOperatorInputs.toSinglePin (h : RootUpperOperatorInputs) : SinglePinOperatorInputs :=
  ⟨VerifiedFold.selected_singlePin, h.middleRootPrime, h.upperBands⟩

end Sarkozy.RecordInduction.Selected
