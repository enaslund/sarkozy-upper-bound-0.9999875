module

public import Supplement.SelectedClosingBudget

/-! The joint coefficient obtained by evaluating the directed entries of
Table 13, before adding the index, wrapping and first-stage L₀ terms. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.PublishedBound

open Sarkozy.Comparison

/-- Table 13's upper endpoint for the combined comparison and mean,
in the units of the closing inequality. -/
def table13JointPrice : ℚ :=
  (63/64)*0.785417906625+(1-1.529526120248)/64 -
    (0.007949257298+0.013289595166+0.006920381923+0.000788314597) -
    0.000716967431+0.000000070807

theorem table13JointPrice_eq : table13JointPrice=9410655495643/12800000000000 := by
  norm_num [table13JointPrice]

/-- Slack of the sufficient separated allowance over the paper's combined endpoint. -/
theorem table13JointPrice_slack : jointBudget-table13JointPrice=2932357/12800000000000 := by
  norm_num [jointBudget,signedBudget,table13JointPrice]

/-- At the printed combined price the conditional induction retains a margin
strictly larger than 2.29 × 10⁻⁷. -/
theorem table13_closing_margin (l : PrimitiveLedger) (h : l.Bounds) :
    jointTheta 6 l.L₀ l.J (wrapCost l) (table13JointPrice : ℝ) < 1-229/10^9 := by
  have base := closes_with_margin l h
  have slack : (jointBudget : ℝ)-(table13JointPrice : ℝ)=2932357/12800000000000 := by
    norm_num [jointBudget,signedBudget,table13JointPrice]
  unfold jointTheta at base ⊢
  linarith only [base,slack]

theorem closes_at_table13 (l : PrimitiveLedger) (h : l.Bounds) :
    jointTheta 6 l.L₀ l.J (wrapCost l) (table13JointPrice : ℝ) < 1 :=
  (table13_closing_margin l h).trans (by norm_num)

end Sarkozy.RecordInduction.Selected.PublishedBound
