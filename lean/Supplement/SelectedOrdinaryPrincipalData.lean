module

public import Supplement.SelectedOrdinaryBaseArms

/-! The signed ordinary-L contribution of an exact exterior support, with the
two honest four-pin center laws kept at their own normalizations. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Principal
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.JointRows.StarOps
variable {p : ℕ} [Fact p.Prime]

def alpha (T : Finset I) (j : I) : ℤ := (∏i∈T,matrix true i j) - ∏i∈T,matrix false i j
noncomputable def amplitude (ν : I→FiniteLaw (ZMod p)) (T : Finset I) (y : ZMod p) : ℝ :=
  ∑j, (alpha T j:ℝ)*((p:ℝ)*(ν j).weight y)

noncomputable def principal (ν : I→FiniteLaw (ZMod p)) (x : Flat p) : ℝ :=
  ∑T∈(univ:Finset (Finset I)).erase ∅,wOp ν T (amplitude ν T) x

theorem alpha_cast (T : Finset I) (j : I) :
    (alpha T j:ℝ)=(∏i∈T,(matrix true i j:ℝ))-∏i∈T,(matrix false i j:ℝ) := by
  simp only [alpha,Int.cast_sub,Int.cast_prod]

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Principal
