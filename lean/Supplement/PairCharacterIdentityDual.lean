module

public import Supplement.SteinbergTable
public import Mathlib.NumberTheory.MulChar.Duality
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Character orthogonality on the split and nonsplit cyclic tori. -/

@[expose] public section

namespace Sarkozy.DLK.PairIdentity

open Finset

/-- The non-self-inverse characters of a finite torus. Inverse pairs are both counted. -/
abbrev Regular (G : Type*) [CommGroup G] := {χ : G →* ℂˣ // χ ^ 2 ≠ 1}

noncomputable instance (G : Type*) [CommGroup G] [Finite G] : Fintype (Regular G) :=
  Fintype.ofFinite {χ : G →* ℂˣ // χ ^ 2 ≠ 1}

end Sarkozy.DLK.PairIdentity
