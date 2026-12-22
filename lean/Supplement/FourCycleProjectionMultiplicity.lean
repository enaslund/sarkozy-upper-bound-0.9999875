module

public import Supplement.FourCycleProjectionTable
public import Supplement.FourCycleFrobenius

/-! The split-torus multiplicity computation for every row occurring in the
ordered-pair decomposition, using Frobenius reciprocity at the base pair. -/

@[expose] public section

namespace Sarkozy.DLK
open Finset Representation Sarkozy.Characters
open scoped Classical

variable {p : ℕ} [Fact p.Prime]
local notation "Γ" => ProjectiveGroup p

/-- The term from the identity in the split torus is the dimension of the
representation. All other terms are the nonidentity split column. -/
theorem pair_multiplicity_split {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (σ : Representation ℂ Γ V) :
    (Module.finrank ℂ (IntertwiningMap σ (pairRep p)) : ℂ) =
      ((p : ℂ) - 1)⁻¹ * ((Module.finrank ℂ V : ℂ) +
        ∑ a ∈ (univ : Finset (ZMod p)ˣ).erase 1, σ.character (splitDilation p a)⁻¹) := by
  rw [pair_multiplicity_torus_average σ, Nat.cast_sub (Fact.out (p := p.Prime)).one_le, Nat.cast_one]
  congr 1
  calc
    _ = ∑ a : (ZMod p)ˣ, σ.character ((splitDilation p) a⁻¹) :=
      (Equiv.sum_comp (Equiv.inv (ZMod p)ˣ) (fun a => σ.character (splitDilation p a))).symm
    _ = _ := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (1 : (ZMod p)ˣ))]
      simp only [inv_one, map_one, Representation.char_one, map_inv, add_comm]

/-- Frobenius reciprocity and the split row alone already determine each
multiplicity. The class-count formula supplies a second computation above. -/
theorem Series.multiplicity_of_splitRow (c : Series p) (hp2 : p ≠ 2)
    (σ : Representation ℂ Γ (Fin c.degree → ℂ))
    (hs : ∀ a : (ZMod p)ˣ, a ≠ 1 → σ.character (splitDilation p a)⁻¹ = c.splitValue a) :
    Module.finrank ℂ (IntertwiningMap σ (pairRep p)) = 1 := by
  have h := pair_multiplicity_split σ
  rw [sum_congr rfl (fun a ha => hs a (ne_of_mem_erase ha)), Module.finrank_fin_fun,
    c.degree_add_splitSum hp2, inv_mul_cancel₀ (sub_ne_zero.mpr (by exact_mod_cast (Fact.out (p := p.Prime)).ne_one))] at h
  exact_mod_cast h


/-- The three remaining rows in the multiplicity computation in §15.
The Steinberg representation has dimension p and split character one.
The sign row is the quadratic character on the diagonal torus. -/
theorem elementary_multiplicities (hp2 : p ≠ 2)
    (sgn : Representation ℂ Γ ℂ) (st : Representation ℂ Γ (Fin p → ℂ))
    (hsgn : ∀ a : (ZMod p)ˣ, a ≠ 1 → sgn.character (splitDilation p a)⁻¹ = chiC p (a : ZMod p))
    (hst : ∀ a : (ZMod p)ˣ, a ≠ 1 → st.character (splitDilation p a)⁻¹ = 1) :
    Module.finrank ℂ (IntertwiningMap (Representation.trivial ℂ Γ ℂ) (pairRep p)) = 1 ∧
    Module.finrank ℂ (IntertwiningMap sgn (pairRep p)) = 0 ∧
    Module.finrank ℂ (IntertwiningMap st (pairRep p)) = 2 := by
  have hp : 1 < p := (Fact.out (p := p.Prime)).one_lt
  have hp₁ : ((p : ℂ) - 1) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne')
  have hcard : ((univ : Finset (ZMod p)ˣ).erase 1).card = (p-1)-1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card_units]
  have hsum : (∑ _a ∈ (univ : Finset (ZMod p)ˣ).erase 1, (1 : ℂ)) = p - 2 := by
    simp only [sum_const, nsmul_eq_mul, mul_one, hcard, Nat.cast_sub (by omega : 1 ≤ p - 1),
      Nat.cast_sub hp.le, Nat.cast_one]
    ring
  have hχ : (∑ a ∈ (univ : Finset (ZMod p)ˣ).erase 1, chiC p (a : ZMod p)) = -1 := by
    have h := Series.degree_add_splitSum (Series.steinbergTwist (p := p)) hp2
    change (p : ℂ) + (∑ a ∈ (univ : Finset (ZMod p)ˣ).erase 1, chiC p (a : ZMod p)) = (p : ℂ)-1 at h
    linear_combination h
  have h₁ := pair_multiplicity_split (p := p) (Representation.trivial ℂ Γ ℂ)
  have h₂ := pair_multiplicity_split sgn
  have h₃ := pair_multiplicity_split st
  have triv (g : Γ) : (Representation.trivial ℂ Γ ℂ).character g = 1 := by
    change LinearMap.trace ℂ ℂ LinearMap.id = _
    simp
  simp only [triv, Module.finrank_self, Nat.cast_one, hsum] at h₁
  rw [sum_congr rfl (fun a ha => hsgn a (ne_of_mem_erase ha)), hχ,
    Module.finrank_self, Nat.cast_one] at h₂
  rw [sum_congr rfl (fun a ha => hst a (ne_of_mem_erase ha)), hsum, Module.finrank_fin_fun] at h₃
  refine ⟨?_, ?_, ?_⟩
  · have e : (_ : ℂ) = 1 := h₁.trans (by field_simp [hp₁]; ring)
    exact_mod_cast e
  · have e : (_ : ℂ) = 0 := h₂.trans (by ring)
    exact_mod_cast e
  · have e : (_ : ℂ) = 2 := h₃.trans (by field_simp [hp₁]; ring)
    exact_mod_cast e


/-- The ordered-pair action and its explicit stabilizer compute multiplicity
one. The full group class counts enter only in the character-weighted traces. -/
theorem constituents_of_projectiveTables (h : ProjectiveCharacterTables) : ConstituentClassification := by
  apply constituents_of_pairDecompositions
  intro p _ hp2
  obtain ⟨T⟩ := h p hp2
  refine ⟨{ T.decomposition with multiplicity := ?_ }⟩
  intro c
  exact c.multiplicity_of_splitRow hp2 (T.rep c) (T.rows c).split

end Sarkozy.DLK
