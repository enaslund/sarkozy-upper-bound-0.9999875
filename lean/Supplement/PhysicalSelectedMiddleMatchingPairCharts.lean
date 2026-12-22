module

public import Supplement.PhysicalSelectedMiddleMatchingPairWeights
public import Supplement.PhysicalSelectedMiddleMatchingPairLaw

/-! The six averaged chart permutations on the two actual matching labels of the
reserved halves. The E₁ chart swaps object coordinates 0 and 1 before applying
the group action, as prescribed in §23. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair.MatchingPair
open Finset Sarkozy.Labellings Sarkozy.OpsFeature Sarkozy.PartV Sarkozy.BlockSpecPaper
  Sarkozy.FirstStagePaper Sarkozy.CancellationSteps Sarkozy.MainAnchor

def orientation (s : Bool) : Fin 2 := if s then 1 else 0

def chartIndex (s : Bool) (i : Fin 3) : Fin 3 := if s then ![1,0,2] i else i

def chartSlot (k : Fin 6) (u : ZMod 6) : ZMod 6 :=
  ![u,chamberRefl 5 u,chamberRefl 1 u,chamberRefl 1 (chamberRefl 5 u),
    chamberRefl 5 (chamberRefl 1 u),chamberRefl 3 u] k

/-- The same physical chamber element acts at both endpoints of any pair. -/
theorem physical_chamber_action : ∀ k s u,
    chartIndex s (Labellings.matching (orientation s) (chartSlot k u)) =
      act s k (chartIndex s (Labellings.matching (orientation s) u)) := by decide +kernel

noncomputable def chartRead (b : Blk) (s : Bool) (i : Fin 3) (x : Half b) : Label b :=
  read b (orientation s) (chartIndex s i) x

def swapTriple (b : Blk) (x : Triple b) : Triple b := fun k=>((x k).2.1,(x k).1,(x k).2.2)

def chartPlace (b : Blk) (s : Bool) (x : Triple b) : Half b :=
  place b (orientation s) (if s then swapTriple b x else x)

theorem chart_read_place (b : Blk) (s : Bool) (i : Fin 3) (x : Triple b) :
    chartRead b s i (chartPlace b s x)=coord b i x := by
  rw [chartRead,chartPlace,read_place]
  cases s <;> fin_cases i <;> rfl

private theorem swap_density (b : Blk) (x : Triple b) : mEB (swapTriple b x)=mEB x := by
  apply prod_congr rfl
  intro k _
  unfold wE
  change (if (x k).2.1 ≠ (x k).1 ∧ (x k).2.1 ≠ (x k).2.2 ∧ (x k).1 ≠ (x k).2.2 then _ else _) = _
  have h : ((x k).2.1 ≠ (x k).1 ∧ (x k).2.1 ≠ (x k).2.2 ∧ (x k).1 ≠ (x k).2.2) ↔
    ((x k).1 ≠ (x k).2.1 ∧ (x k).1 ≠ (x k).2.2 ∧ (x k).2.1 ≠ (x k).2.2) := by grind
  split_ifs <;> grind

theorem chart_expectation (w : Target.Weil) (b : Blk) (s : Bool) (f : Half b → ℝ) :
    halfE w b (orientation s) f = E b (fun x=>f (chartPlace b s x)) := by
  rw [physical_expectation]
  cases s
  · rfl
  · let e : Triple b ≃ Triple b := ⟨swapTriple b,swapTriple b,fun _=>rfl,fun _=>rfl⟩
    apply Fintype.sum_equiv e
    intro x
    change mEB x*f (place b (orientation true) x) = mEB (swapTriple b x)*f (place b (orientation true) x)
    rw [swap_density]

end Sarkozy.RecordInduction.Selected.Repair.MatchingPair
