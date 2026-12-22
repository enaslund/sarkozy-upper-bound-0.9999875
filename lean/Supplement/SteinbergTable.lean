module

public import Supplement.SteinbergDeterminant
public import Supplement.SteinbergQuotient
public import Supplement.PrincipalSeriesTable

/-! The twisted Steinberg row of §15 is the determinant-square-class twist of
the permutation representation on the line modulo constant functions. -/

@[expose] public section

namespace Sarkozy.DLK
open Representation Finset Sarkozy.Target

variable {p : ℕ} [Fact p.Prime]
local notation "Γ" => ProjectiveGroup p
local notation "K" => GaloisField p 2
noncomputable local instance : Fintype K := Fintype.ofFinite _
attribute [local instance] torusFintype

theorem Steinberg.rows (hp2 : p ≠ 2) (α : K)
    (ha : FiniteField.frobeniusAlgHom (ZMod p) K α ≠ α) :
    SeriesRows .steinbergTwist hp2 α ha (representation (signCharacter p)) := by
  constructor
  · change (representation (signCharacter p)).character (unipotentClass p)⁻¹ = 0
    rw [character_formula, show (unipotentClass p).val = projectiveTranslation from rfl,
      fixedLines_translation]
    simp
  · intro a ha'
    change (representation (signCharacter p)).character (splitDilation p a)⁻¹ = _
    rw [character_formula, sign_split, show (splitDilation p a).val = projectiveDilation a from rfl,
      fixedLines_dilation ha']
    norm_num [Series.splitValue]
  · intro s hs
    change (representation (signCharacter p)).character (nonsplitClass α ha s)⁻¹ = _
    rw [character_formula, sign_nonsplit hp2, show (nonsplitClass α ha s).val =
      normOneProjectivePerm (quadratic_rank p) α ha s from rfl, fixedLines_nonsplit _ _ _ hs]
    simp [Series.nonsplitValue]

/-- Only the cuspidal family needs new realizations on the character side. -/
structure CuspidalData (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) where
  rep : ∀ ν : NormOneTorus (ZMod p) (GaloisField p 2) →* ℂˣ,
    ν^2 ≠ 1 → Representation ℂ (ProjectiveGroup p) (Fin (p-1) → ℂ)
  rows : ∀ ν hν, SeriesRows (.cuspidal ν hν) hp2
    (quadraticBasisElement p).val (quadraticBasisElement p).property (rep ν hν)

variable {hp2 : p ≠ 2}

noncomputable def CuspidalData.remaining (D : CuspidalData p hp2) : RemainingSeries p hp2 where
  cuspidal := D.rep
  cuspidalRows := D.rows
  twisted := Steinberg.representation (Steinberg.signCharacter p)
  twistedRows := Steinberg.rows hp2 _ _

structure CuspidalProjectiveTable (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) extends CuspidalData p hp2 where
  count : ClassCount (quadraticBasisElement p).val (quadraticBasisElement p).property
  spans : Submodule.span ℂ {v : PairSpace p | Elementary p v ∨
    ∃ (c : Series p) (f : IntertwiningMap (toCuspidalData.remaining.rep c) (pairRep p))
      (x : Fin c.degree → ℂ), f x = v} = ⊤

noncomputable def CuspidalProjectiveTable.toResidual (T : CuspidalProjectiveTable p hp2) :
    ResidualProjectiveTable p hp2 where
  toRemainingSeries := T.toCuspidalData.remaining
  count := T.count
  spans := T.spans

def CuspidalProjectiveTables : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2), Nonempty (CuspidalProjectiveTable p hp2)

theorem CuspidalProjectiveTables.toResidual (h : CuspidalProjectiveTables) : ResidualProjectiveTables :=
  fun p _ hp2 => (h p hp2).map CuspidalProjectiveTable.toResidual

end Sarkozy.DLK
