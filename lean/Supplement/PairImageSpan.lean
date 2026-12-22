module

public import Supplement.CharacterSpan
public import Supplement.ProjectiveCharacterInputs

/-! Spanning in the ordered-pair module follows from a character identity.
The auxiliary subrepresentation contains the images of the individual
intertwiners, so restricting their codomain preserves their multiplicity. -/

@[expose] public section

namespace Sarkozy.DLK
open Representation Sarkozy.Target

variable {p : ℕ} [Fact p.Prime] {hp2 : p ≠ 2}
local notation "Γ" => ProjectiveGroup p
local notation "lineRep" => Principal.onLines (p := p) 1
local notation "triv" => Representation.trivial ℂ Γ ℂ
noncomputable local instance pairSpanGroupFintype : Fintype Γ := Fintype.ofFinite _

namespace CharacterSpan

/-- Generators before identifying the line representation images with elementary modes. -/
inductive Image (D : CuspidalData p hp2) : PairSpace p → Prop where
  | line (f : IntertwiningMap lineRep (pairRep p)) (x) : Image D (f x)
  | constant (f : IntertwiningMap triv (pairRep p)) (x) : Image D (f x)
  | series (c : Series p) (f : IntertwiningMap (D.remaining.rep c) (pairRep p)) (x) : Image D (f x)

noncomputable def imageSpace (D : CuspidalData p hp2) : Subrepresentation (pairRep p) where
  toSubmodule := Submodule.span ℂ {v | Image D v}
  apply_mem_toSubmodule g v hv := by
    induction hv using Submodule.span_induction with
    | mem x h =>
      apply Submodule.subset_span
      cases h with
      | line f x =>
        rw [← IntertwiningMap.isIntertwining _ _ f]
        exact Image.line f _
      | constant f x =>
        rw [← IntertwiningMap.isIntertwining _ _ f]
        exact Image.constant f _
      | series c f x =>
        rw [← IntertwiningMap.isIntertwining _ _ f]
        exact Image.series c f _
    | zero => simp only [map_zero, Submodule.zero_mem]
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

def tableCharacters (D : CuspidalData p hp2) : Set (Γ → ℂ) :=
  {f | f = (lineRep).character ∨ f = (triv).character ∨ ∃ c : Series p, f = (D.remaining.rep c).character}

/-- A character identity putting the pair character in the span of the table
rows forces the intertwiners to span the pair module. -/
theorem all_images_of_character (D : CuspidalData p hp2)
    (h : (pairRep p).character ∈ Submodule.span ℂ (tableCharacters D)) : (imageSpace D).toSubmodule = ⊤ := by
  apply top_of_defect_self
  have incl : Submodule.span ℂ (tableCharacters D) ≤ LinearMap.ker (defect (imageSpace D)) := by
    apply Submodule.span_le.mpr
    intro f hf
    rcases hf with rfl | rfl | ⟨c,rfl⟩
    · exact defect_zero (imageSpace D) lineRep fun j x => Submodule.subset_span (Image.line (D := D) j x)
    · exact defect_zero (imageSpace D) triv fun j x => Submodule.subset_span (Image.constant (D := D) j x)
    · exact defect_zero (imageSpace D) (D.remaining.rep c) fun j x => Submodule.subset_span (Image.series (D := D) c j x)
  exact incl h

end CharacterSpan
end Sarkozy.DLK
