module

public import Supplement.PairCharacterIdentity
public import Supplement.PairElementaryImages
public import Supplement.PairImageSpan

/-! For the ordered-pair representation, the character formula implies that
the specified intertwiners and the elementary modes already span. -/

@[expose] public section

namespace Sarkozy.DLK
open Representation Finset Sarkozy.Target Sarkozy.DLK.CharacterSpan
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {hp2 : p ≠ 2}
local notation "Γ" => ProjectiveGroup p
local notation "k" => ZMod p
local notation "K" => GaloisField p 2
local notation "U" => NormOneTorus k K
noncomputable local instance spanFieldFintype : Fintype K := Fintype.ofFinite _
noncomputable local instance spanGroupFintype : Fintype Γ := Fintype.ofFinite _
attribute [local instance] torusFintype

private theorem trivial_char : (trivial ℂ Γ ℂ).character = fun _ => 1 := by
  funext g
  change LinearMap.trace ℂ ℂ LinearMap.id = _
  simp

theorem CuspidalData.pairCharacter_mem (D : CuspidalData p hp2) :
    (pairRep p).character ∈ Submodule.span ℂ (tableCharacters D) := by
  classical
  let M := Submodule.span ℂ (tableCharacters D)
  let L := (Principal.onLines (p := p) 1).character
  let T := (trivial ℂ Γ ℂ).character
  let χ := fun c : Series p => (D.remaining.rep c).character
  let P := fun μ : PairIdentity.Regular kˣ => χ (.principal μ.val μ.property)
  let C := fun ν : PairIdentity.Regular U => χ (.cuspidal ν.val ν.property)
  have hχ (c : Series p) : χ c ∈ M := Submodule.subset_span (s := tableCharacters D) (Or.inr (Or.inr ⟨c,rfl⟩))
  have hL : L ∈ M := Submodule.subset_span (s := tableCharacters D) (Or.inl rfl)
  have hT : T ∈ M := Submodule.subset_span (s := tableCharacters D) (Or.inr (Or.inl rfl))
  have hsum : (4:ℂ) • L + (2:ℂ) • χ .steinbergTwist + (∑ μ, P μ) + (∑ ν, C ν) - (2:ℂ) • T ∈ M :=
    M.sub_mem (M.add_mem (M.add_mem (M.add_mem (M.smul_mem _ hL) (M.smul_mem _ (hχ _)))
        (M.sum_mem fun _ _ => hχ _)) (M.sum_mem fun _ _ => hχ _)) (M.smul_mem _ hT)
  have heq : (pairRep p).character =
      (2⁻¹:ℂ) • ((4:ℂ) • L + (2:ℂ) • χ .steinbergTwist + (∑ μ, P μ) + (∑ ν, C ν) - (2:ℂ) • T) := by
    funext g
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, Finset.sum_apply,
      T, trivial_char, L, P, C, χ]
    linear_combination (1/2 : ℂ) * PairIdentity.character D g
  rw [heq]
  exact M.smul_mem _ hsum

/-- The span in the paper's ordered-pair decomposition, obtained from the
three cuspidal character rows together with the previously constructed rows. -/
theorem CuspidalData.spans (D : CuspidalData p hp2) :
    Submodule.span ℂ {v : PairSpace p | Elementary p v ∨
      ∃ (c : Series p) (f : IntertwiningMap (D.remaining.rep c) (pairRep p))
        (x : Fin c.degree → ℂ), f x = v} = ⊤ := by
  have he := all_images_of_character D D.pairCharacter_mem
  rw [eq_top_iff, ← he]
  apply Submodule.span_le.mpr
  intro v hv
  have inc : Submodule.span ℂ {v : PairSpace p | Elementary p v} ≤
      Submodule.span ℂ {v : PairSpace p | Elementary p v ∨
        ∃ (c : Series p) (f : IntertwiningMap (D.remaining.rep c) (pairRep p))
          (x : Fin c.degree → ℂ), f x = v} := Submodule.span_mono fun _ h => Or.inl h
  cases hv with
  | line f x => exact inc (line_intertwiner_mem_elementary f x)
  | constant f x => exact inc (trivial_intertwiner_mem_elementary f x)
  | series c f x => exact Submodule.subset_span (Or.inr ⟨c,f,x,rfl⟩)

/-- The only remaining representation-theoretic witnesses for §15 are the
cuspidal representations with their printed character rows. -/
def CuspidalRealizations : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2), Nonempty (CuspidalData p hp2)

theorem CuspidalRealizations.toSpanning (h : CuspidalRealizations) : CuspidalSpanning := by
  intro p hp hp2
  obtain ⟨D⟩ := h p hp2
  exact ⟨⟨D, D.spans⟩⟩

end Sarkozy.DLK
