module

public import Supplement.PhysicalUpperLEInvariant

/-! The bounded Neumann repair on the supported charts preserves every
simultaneous relabelling of the raw pair and its target marginals. -/
@[expose] public section

namespace Sarkozy.RecordInduction.UpperRepair.LE

open Finset Sarkozy.F7Repair Sarkozy.Structured Sarkozy.Recentering Sarkozy.UpperComparison

variable {X : Type*} [Fintype X] {ν : FiniteLaw (X × X)} {m : FiniteLaw X}

/-- Properties of the corrected probability law on the original full charts. -/
structure InvariantCoupling (ν : FiniteLaw (X × X)) (m : FiniteLaw X) (C : ℝ) where
  law : FiniteLaw (X × X)
  left : ∀ x, mX law x = m.weight x
  right : ∀ y, mY law y = m.weight y
  invariant : ∀ s : PairSymmetry ν m, ∀ x y, law.weight (s.left x,s.right y) = law.weight (x,y)
  change : ∀ x y, |law.weight (x,y)-ν.weight (x,y)| ≤ 2*C*ν.weight (x,y)
  additive : ∃ f g : X → ℝ, (∀ x, |f x| ≤ C) ∧ (∀ y, |g y| ≤ C) ∧
    ∀ x y, law.weight (x,y) = ν.weight (x,y) * (1+f x+g y)

theorem InvariantEstimates.exists_invariant_coupling (D : InvariantEstimates ν m) :
    Nonempty (InvariantCoupling ν m (denseFN D.N D.U D.K D.ρ (residualCap ν m D.ρ))) := by
  let C := denseFN D.N D.U D.K D.ρ (residualCap ν m D.ρ)
  obtain ⟨f,g,fs,gs,hf,hg,rows,cols⟩ := D.toNeumann.exists_repair_in_spaces
  change ∀ x, |f x| ≤ C at hf
  change ∀ y, |g y| ≤ C at hg
  have fInv := (show (fun x : SX ν => f x.val) ∈ leftSpace ν m from fs).2
  have gInv := (show (fun y : SY ν => g y.val) ∈ rightSpace ν m from gs).2
  let Q : FiniteLaw (X × X) := {
    weight := fun z => ν.weight z * (1+f z.1+g z.2)
    nonneg := fun z => mul_nonneg (ν.nonneg z) (by
      have f0 := (abs_le.mp (hf z.1)).1
      have g0 := (abs_le.mp (hg z.2)).1
      have gate : 2*C < 1 := D.gate
      linarith)
    total := by rw [Fintype.sum_prod_type]; simpa only [rows] using m.total }
  refine ⟨⟨Q, rows, cols, ?_, ?_, ⟨f,g,hf,hg,fun _ _ => rfl⟩⟩⟩
  · intro s x y
    change ν.weight (s.left x,s.right y) * _ = ν.weight (x,y) * _
    rw [s.pair]
    by_cases hz : ν.weight (x,y) = 0
    · simp [hz]
    · have hx : mX ν x ≠ 0 := fun h => hz (weight_eq_zero_of_mX ν h y)
      have hy : mY ν y ≠ 0 := fun h => hz (weight_eq_zero_of_mY ν h x)
      have fx : f (s.left x) = f x := fInv s ⟨x,hx⟩
      have gy : g (s.right y) = g y := gInv s ⟨y,hy⟩
      rw [fx,gy]
  · intro x y
    change |ν.weight (x,y) * (1+f x+g y)-ν.weight (x,y)| ≤ _
    rw [show ν.weight (x,y)*(1+f x+g y)-ν.weight (x,y)=(f x+g y)*ν.weight (x,y) by ring,
      abs_mul,abs_of_nonneg (ν.nonneg _)]
    apply mul_le_mul_of_nonneg_right _ (ν.nonneg _)
    linarith [abs_add_le (f x) (g y),hf x,hg y]

end Sarkozy.RecordInduction.UpperRepair.LE
