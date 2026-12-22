module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Detecting when the images of specified intertwiners span a finite group
representation. The character pairing computes the dimension of maps landing
in a subrepresentation and compares it with the full intertwining space. -/

@[expose] public section

namespace Sarkozy.DLK.CharacterSpan
open Representation Finset Module

variable {G V W : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {ρ : Representation ℂ G V} (S : Subrepresentation ρ) (σ : Representation ℂ G W)

private def includeMaps :
    IntertwiningMap σ S.toRepresentation →ₗ[ℂ] IntertwiningMap σ ρ where
  toFun f := { toLinearMap := S.toSubmodule.subtype.comp f.toLinearMap
               isIntertwining' := fun g => LinearMap.ext fun w => congrArg Subtype.val (IntertwiningMap.isIntertwining _ _ f g w) }
  map_add' f h := by ext w; rfl
  map_smul' c f := by ext w; rfl

omit [Fintype G] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
private theorem includeMaps_injective : Function.Injective (includeMaps S σ) := by
  intro f h he
  apply DFunLike.ext
  intro w
  exact Subtype.ext (congrArg (fun F : IntertwiningMap σ ρ => F w) he)

/-- Evaluate the multiplicity lost when the target is restricted to a
subrepresentation. The functional acts on arbitrary character combinations. -/
noncomputable def defect : (G → ℂ) →ₗ[ℂ] ℂ where
  toFun f := (Nat.card G : ℂ)⁻¹ * ∑ g : G, (ρ.character g - S.toRepresentation.character g) * f g⁻¹
  map_add' f h := by simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [mul_left_comm _ c, ← mul_sum, mul_left_comm _ c]

theorem defect_character :
    defect S σ.character = (finrank ℂ (IntertwiningMap σ ρ) : ℂ) -
      (finrank ℂ (IntertwiningMap σ S.toRepresentation) : ℂ) := by
  change (Nat.card G : ℂ)⁻¹ * ∑ g : G, (ρ.character g - S.toRepresentation.character g) * σ.character g⁻¹ = _
  simp only [sub_mul, sum_sub_distrib, mul_sub, card_inv_mul_sum_char_mul_char_eq_finrank]

theorem defect_zero (h : ∀ (f : IntertwiningMap σ ρ) (x : W), f x ∈ S) :
    defect S σ.character = 0 := by
  have hs : Function.Surjective (includeMaps S σ) := by
    intro f
    refine ⟨{ toLinearMap := f.toLinearMap.codRestrict S.toSubmodule (h f)
              isIntertwining' := fun g => LinearMap.ext fun w => Subtype.ext (IntertwiningMap.isIntertwining _ _ f g w) }, ?_⟩
    ext w; rfl
  have eqdim := (LinearEquiv.ofBijective (includeMaps S σ) ⟨includeMaps_injective S σ, hs⟩).finrank_eq
  rw [defect_character, eqdim, sub_self]

/-- If restricting the codomain loses no endomorphisms, the identity factors
through that restriction and hence the subrepresentation is the whole space. -/
theorem top_of_defect_self (h : defect S ρ.character = 0) : S.toSubmodule = ⊤ := by
  rw [defect_character, sub_eq_zero] at h
  have eqdim : finrank ℂ (IntertwiningMap ρ S.toRepresentation) =
      finrank ℂ (IntertwiningMap ρ ρ) := by exact_mod_cast h.symm
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eqdim).mp
    (includeMaps_injective S ρ)
  obtain ⟨f,hf⟩ := surj (IntertwiningMap.id ρ)
  apply Submodule.eq_top_iff'.mpr
  intro v
  have hv : (f v).val = v := congrArg (fun F : IntertwiningMap ρ ρ => F v) hf
  exact hv ▸ (f v).property

end Sarkozy.DLK.CharacterSpan
