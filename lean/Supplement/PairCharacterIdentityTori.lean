module

public import Supplement.PairCharacterIdentityDual

/-! Orthogonality after removing the two self-inverse torus characters. -/

@[expose] public section

namespace Sarkozy.DLK.PairIdentity
open Finset

variable {G : Type*} [CommGroup G] [Fintype G] [IsCyclic G]

private noncomputable local instance : Fintype (G →* ℂˣ) := Fintype.ofFinite _

private theorem two_exceptional (η : G →* ℂˣ) (hη : η ≠ 1) (hs : η^2 = 1) :
    (univ.filter fun χ : G →* ℂˣ => χ^2 = 1) = {η, 1} := by
  classical
  symm
  apply eq_of_subset_of_card_le
  · intro χ h
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl
    · exact mem_filter.mpr ⟨mem_univ _, hs⟩
    · exact mem_filter.mpr ⟨mem_univ _, MonoidHom.ext fun a => by
        simp only [MonoidHom.pow_apply, MonoidHom.one_apply, one_pow]⟩
  · simpa [hη] using torus_square_roots_card_le_two (G := G) 1

theorem regular_card (η : G →* ℂˣ) (hη : η ≠ 1) (hs : η^2 = 1) :
    Fintype.card (Regular G) + 2 = Fintype.card G := by
  classical
  have h := Fintype.card_subtype_compl (fun χ : G →* ℂˣ => χ^2 = 1)
  have ex : Fintype.card {χ : G →* ℂˣ // χ^2 = 1} = 2 := by
    rw [Fintype.card_subtype, two_exceptional η hη hs]
    simp [hη]
  have hc := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ
  simp only [Nat.card_eq_fintype_card] at hc
  have hle := Fintype.card_le_of_injective (fun χ : {χ : G →* ℂˣ // χ^2 = 1} => χ.val)
    Subtype.val_injective
  have hm : Fintype.card (Regular G) = Fintype.card {χ : G →* ℂˣ // ¬χ^2 = 1} :=
    Fintype.card_congr (Equiv.refl _)
  omega

omit [IsCyclic G] in
private theorem dual_vanish {a : G} (ha : a ≠ 1) :
    ∑ χ : G →* ℂˣ, (χ a : ℂ) = 0 := by
  obtain ⟨χ,hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ ha
  apply eq_zero_of_mul_eq_self_left (show (χ a : ℂ) ≠ 1 from fun e => hχ (Units.ext e))
  simp only [mul_sum, ← Units.val_mul, ← MonoidHom.mul_apply]
  exact Fintype.sum_bijective _ (Group.mulLeft_bijective χ) _ _ fun _ => rfl

theorem regular_sum (η : G →* ℂˣ) (hη : η ≠ 1) (hs : η^2 = 1) {a : G} (ha : a ≠ 1) :
    (∑ χ : Regular G, (χ.val a : ℂ)) = -1 - (η a : ℂ) := by
  classical
  have h := sum_filter_add_sum_filter_not (univ : Finset (G →* ℂˣ)) (fun χ => χ^2 = 1)
    (fun χ => (χ a : ℂ))
  rw [dual_vanish ha, two_exceptional η hη hs] at h
  simp only [mem_singleton, hη, not_false_eq_true, sum_insert, sum_singleton,
    MonoidHom.one_apply, Units.val_one] at h
  change (∑ χ : {χ : G →* ℂˣ // χ^2 ≠ 1}, (χ.val a : ℂ)) = _
  have hh := sum_subtype (p := fun χ : G →* ℂˣ => χ^2 ≠ 1)
    (F := inferInstanceAs (Fintype (Regular G)))
    (univ.filter fun χ : G →* ℂˣ => χ^2 ≠ 1) (fun χ => by simp) (fun χ => (χ a : ℂ))
  rw [← hh]
  linear_combination h

theorem regular_value (η : G →* ℂˣ) (hη : η ≠ 1) (hs : η^2 = 1) {a : G} (ha : a ≠ 1) :
    (∑ χ : Regular G, ((χ.val a : ℂ) + (χ.val⁻¹ a : ℂ))) = -2 - 2*(η a : ℂ) := by
  have hi : a⁻¹ ≠ 1 := inv_ne_one.mpr ha
  have ho := regular_sum η hη hs hi
  simp only [map_inv] at ho
  have hv : (η a)^2 = 1 := DFunLike.congr_fun hs a
  have hηa : (η a)⁻¹ = η a := inv_eq_of_mul_eq_one_right ((sq (η a)).symm.trans hv)
  rw [hηa] at ho
  simp only [sum_add_distrib, MonoidHom.inv_apply]
  rw [regular_sum η hη hs ha, ho]
  ring

end Sarkozy.DLK.PairIdentity
