module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Basic.Real.Basic

/-! The four-cycle estimate of Section 15 on the entire projective line. -/
@[expose] public section
open Finset
open scoped BigOperators

namespace Sarkozy.ProjectiveFourCycle

/-- Homogeneous representative of a projective point, with infinity represented by (1,0). -/
def rep (p : ℕ) : Option (ZMod p) → ZMod p × ZMod p
  | some x => (x,1)
  | none => (1,0)

def det {p : ℕ} (a b : ZMod p × ZMod p) : ZMod p := a.1*b.2-a.2*b.1

def pairs (p : ℕ) [Fact p.Prime] : Finset (Option (ZMod p) × Option (ZMod p)) :=
  univ.filter (fun x => x.1 ≠ x.2)

def entry (p : ℕ) [Fact p.Prime] (x z : Option (ZMod p) × Option (ZMod p)) : ℤ :=
  quadraticChar (ZMod p)
    (det (rep p z.1) (rep p x.1) * det (rep p z.1) (rep p x.2) *
      (det (rep p z.2) (rep p x.1) * det (rep p z.2) (rep p x.2)))

set_option warn.sorry false in
theorem four_cycle_bound (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (v : Option (ZMod p) × Option (ZMod p) → ℝ) :
    |∑ x ∈ pairs p, ∑ z ∈ pairs p, v x * (entry p x z : ℝ) * v z| ≤
      2 * (p : ℝ) * ∑ x ∈ pairs p, v x ^ 2 := by
  sorry

end Sarkozy.ProjectiveFourCycle
