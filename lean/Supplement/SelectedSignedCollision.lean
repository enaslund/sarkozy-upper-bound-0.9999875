module

public import Supplement.SelectedMiddleCollisionVerified
public import Sarkozy.SignedDecomp.Paper

/-! The collision estimate at the actual prime radius in the signed Gram,
before any of the piecewise roundings. -/
@[expose] public section
namespace Sarkozy.RecordInduction.VerifiedFold

open Sarkozy.PrimeGram Sarkozy.SignedComponents Sarkozy.SignedDecomp Sarkozy.SignedEstimates
  Sarkozy.Labellings Sarkozy.PartV Sarkozy.MiddleRecords

/-- Part (d) of the conditional collision lemma at its literal unrounded price. -/
theorem native_collision {p : ℕ} [Fact p.Prime] (h3 : p%4 = 3) (h19 : 19 ≤ p)
    (hne : (injLabellings (ZMod p) (foldGraph (Fin 2))).Nonempty) :
    CollisionBound hne (cColS (p:ℝ)⁻¹ (√(p:ℝ))⁻¹ (√(1-eZero (p:ℝ)⁻¹))) := by
  intro f g hf hg
  have hR : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have h3' : Fintype.card (ZMod p) % 4 = 3 := by rwa [ZMod.card]
  have h19' : 19 ≤ Fintype.card (ZMod p) := by rwa [ZMod.card]
  have hs := collisionSingles_actual_bound hne hR h3' h19' f g hf hg
  have ho := collisionOverlap_actual hne hR h3' h19' f g
  rw [ZMod.card] at hs ho ⊢
  let x := (p:ℝ)⁻¹
  let t := (√(p:ℝ))⁻¹
  let e := e0 p
  have hp19 : (19:ℝ) ≤ p := by exact_mod_cast h19
  have hprice : cColS x t (√(1-eZero x)) = singlePrice x t e + 288*x/(1-x)/(1-e) := by
    have hx : eZero x = e := eZero_inv (by linarith)
    unfold cColS
    rw [hx]
    unfold singlePrice gamma5 a5 b5
    rw [div_pow]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have overlap : (288*x/(1-x)/(1-e))*x = 288/((p:ℝ)*(p-1))/(1-e) := by
    have hp : (p:ℝ) ≠ 0 := by linarith
    have hp1 : (p:ℝ)-1 ≠ 0 := by linarith
    have hx : 1-(p:ℝ)⁻¹ ≠ 0 := sub_ne_zero.mpr (ne_of_gt (inv_lt_one_of_one_lt₀ (by linarith : (1:ℝ)<p)))
    dsimp [x]
    field_simp
  rw [collision_form_identity,hprice,add_mul,overlap,add_mul]
  exact (abs_sub _ _).trans (add_le_add hs ho)

end Sarkozy.RecordInduction.VerifiedFold
