module

public import Supplement.FourCycleActionOrbit
public import Supplement.FourCycleNonsplitTrace

/-! # The nonsplit trace permutations as elements of the projective group

In the basis `1, α` of the quadratic field, multiplication by an extension
unit is a plane automorphism. Its action on the paper's chart agrees with the
permutation already used to evaluate the nonsplit twisted trace.
-/

@[expose] public section

namespace Sarkozy.DLK

open Sarkozy.Target

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Fintype K] [Algebra (ZMod p) K]

local notation "ι" => algebraMap (ZMod p) K
local notation "U" => NormOneTorus (ZMod p) K

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- Coordinates in the basis `1,α` of the quadratic extension. -/
def quadraticCoords (α : K) : (ZMod p × ZMod p) →ₗ[ZMod p] K where
  toFun z := ι z.1 + ι z.2 * α
  map_add' x y := by simp [add_mul]; ring
  map_smul' c z := by simp [Algebra.smul_def, mul_add, mul_assoc]

omit [Fintype K] in
theorem quadraticCoords_injective {α : K}
    (ha : FiniteField.frobeniusAlgHom (ZMod p) K α ≠ α) :
    Function.Injective (quadraticCoords (p := p) α) := by
  apply (injective_iff_map_eq_zero _).2
  intro z hz
  change ι z.1 + ι z.2 * α = 0 at hz
  have he := congrArg (FiniteField.frobeniusAlgHom (ZMod p) K) hz
  rw [map_add, map_mul, AlgHom.commutes, AlgHom.commutes, map_zero] at he
  have hd : ι z.2 * (FiniteField.frobeniusAlgHom (ZMod p) K α - α) = 0 := by
    linear_combination he - hz
  have hy : ι z.2 = 0 := (mul_eq_zero.mp hd).resolve_right (sub_ne_zero.mpr ha)
  rw [hy, zero_mul, add_zero] at hz
  exact Prod.ext ((map_eq_zero ι).mp hz) ((map_eq_zero ι).mp hy)

noncomputable def quadraticCoordEquiv (h₂ : Module.finrank (ZMod p) K = 2)
    (α : K) (ha : FiniteField.frobeniusAlgHom (ZMod p) K α ≠ α) :
    (ZMod p × ZMod p) ≃ₗ[ZMod p] K :=
  (quadraticCoords α).linearEquivOfInjective (quadraticCoords_injective ha)
    (by simp [Module.finrank_prod, h₂])

private theorem quadraticCoordEquiv_rep (h₂ : Module.finrank (ZMod p) K = 2)
    (α : K) (ha : FiniteField.frobeniusAlgHom (ZMod p) K α ≠ α) (x : Option (ZMod p)) :
    quadraticCoordEquiv h₂ α ha (projRep p x) = (normOneProjectiveRep α ha x : K) := by
  change quadraticCoords α (projRep p x) = _
  cases x <;> simp [quadraticCoords, projRep, normOneProjectiveRep]

/-- Multiplication by an extension-field unit in the basis `1, α`. -/
noncomputable def quadraticMultiplication (h₂ : Module.finrank (ZMod p) K = 2)
    (α : K) (ha : FiniteField.frobeniusAlgHom (ZMod p) K α ≠ α) (ξ : Kˣ) : PlaneAut p :=
  let B := quadraticCoordEquiv h₂ α ha
  (B.trans (ξ.mulLeftLinearEquiv (ZMod p) K)).trans B.symm

/-- Projectivizing multiplication by `ξ` gives its Frobenius ratio acting on the torus. -/
theorem quadraticMultiplication_projective (h₂ : Module.finrank (ZMod p) K = 2)
    (α : K) (ha : FiniteField.frobeniusAlgHom (ZMod p) K α ≠ α) (ξ : Kˣ) :
    projectiveLinearAction p (quadraticMultiplication h₂ α ha ξ) =
      normOneProjectivePerm h₂ α ha (frobeniusRatio h₂ ξ) := by
  let B := quadraticCoordEquiv h₂ α ha
  let A := quadraticMultiplication h₂ α ha ξ
  refine Equiv.ext fun x => ?_
  let y := normOneProjectivePerm h₂ α ha (frobeniusRatio h₂ ξ) x
  obtain ⟨c, hc⟩ := normOneProjectivePerm_of_field_mul h₂ α ha ξ x
  have he : A (projRep p x) = (c : ZMod p) • projRep p y := by
    apply B.injective
    change B (B.symm ((ξ : K) * B (projRep p x))) = B ((c : ZMod p) • projRep p y)
    rw [B.apply_symm_apply, map_smul, Algebra.smul_def]
    change (ξ : K) * quadraticCoordEquiv h₂ α ha (projRep p x) =
      ι (c : ZMod p) * quadraticCoordEquiv h₂ α ha (projRep p y)
    rw [quadraticCoordEquiv_rep, quadraticCoordEquiv_rep]
    exact congrArg Units.val hc
  change linePoint (A (projRep p x)) = y
  rw [he, linePoint_smul _ c.ne_zero, linePoint_projRep]

/-- Every nonsplit permutation used in the trace formula is in the concrete
image of the linear group on the projective line. -/
theorem normOneProjectivePerm_mem (h₂ : Module.finrank (ZMod p) K = 2)
    (α : K) (ha : FiniteField.frobeniusAlgHom (ZMod p) K α ≠ α) (s : U) :
    normOneProjectivePerm h₂ α ha s ∈ ProjectiveGroup p := by
  obtain ⟨ξ, rfl⟩ := frobeniusRatio_surjective h₂ s
  exact ⟨_, quadraticMultiplication_projective h₂ α ha ξ⟩

end Sarkozy.DLK
