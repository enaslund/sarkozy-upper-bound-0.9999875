module

public import Supplement.PrincipalSeriesRows

/-! The projective character table of §15 after constructing the principal series. -/

@[expose] public section

namespace Sarkozy.DLK
open Representation

variable {p : ℕ} [Fact p.Prime]
local notation "Γ" => ProjectiveGroup p
local notation "U" => NormOneTorus (ZMod p) (GaloisField p 2)

structure RemainingSeries (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) where
  cuspidal : ∀ ν : NormOneTorus (ZMod p) (GaloisField p 2) →* ℂˣ,
    ν^2 ≠ 1 → Representation ℂ (ProjectiveGroup p) (Fin (p-1) → ℂ)
  cuspidalRows : ∀ ν hν, SeriesRows (.cuspidal ν hν) hp2
    (quadraticBasisElement p).val (quadraticBasisElement p).property (cuspidal ν hν)
  twisted : Representation ℂ (ProjectiveGroup p) (Fin p → ℂ)
  twistedRows : SeriesRows .steinbergTwist hp2
    (quadraticBasisElement p).val (quadraticBasisElement p).property twisted

variable {hp2 : p ≠ 2}

noncomputable def RemainingSeries.rep (R : RemainingSeries p hp2) :
    (c : Series p) → Representation ℂ Γ (Fin c.degree → ℂ)
  | .principal μ _ => Principal.representation μ
  | .cuspidal ν hν => R.cuspidal ν hν
  | .steinbergTwist => R.twisted

theorem RemainingSeries.rows (R : RemainingSeries p hp2) (c : Series p) :
    SeriesRows c hp2 (quadraticBasisElement p).val (quadraticBasisElement p).property (R.rep c) := by
  cases c with
  | principal μ hμ => exact Principal.rows μ hμ hp2 _ _
  | cuspidal ν hν => exact R.cuspidalRows ν hν
  | steinbergTwist => exact R.twistedRows

structure ResidualProjectiveTable (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) extends RemainingSeries p hp2 where
  count : ClassCount (quadraticBasisElement p).val (quadraticBasisElement p).property
  spans : Submodule.span ℂ {v : PairSpace p | Elementary p v ∨
    ∃ (c : Series p) (f : IntertwiningMap (toRemainingSeries.rep c) (pairRep p))
      (x : Fin c.degree → ℂ), f x = v} = ⊤

noncomputable def ResidualProjectiveTable.toTable (T : ResidualProjectiveTable p hp2) :
    ProjectiveCharacterTable p hp2 where
  count := T.count
  rep := T.toRemainingSeries.rep
  rows := T.toRemainingSeries.rows
  spans := T.spans

def ResidualProjectiveTables : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2), Nonempty (ResidualProjectiveTable p hp2)

theorem ResidualProjectiveTables.toTables (h : ResidualProjectiveTables) : ProjectiveCharacterTables :=
  fun p _ hp2 => (h p hp2).map ResidualProjectiveTable.toTable

end Sarkozy.DLK
