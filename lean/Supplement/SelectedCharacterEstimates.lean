module

public import Supplement.SelectedCuspidalDescent
public import Supplement.SelectedTwoVariable

/-! The physical character estimates used in the selected cardinality
theorem, from the external geometric and ordinary character table inputs. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected

theorem character_estimates_of_literature
    (curves : Target.MovingTrace.LiteratureCurves) (characters : DLK.OrdinaryCuspidalTable) :
    Target.Weil ∧ Target.MovingRoot ∧ Target.FourCycle :=
  ⟨curves.weil_and_movingRoot.1, curves.weil_and_movingRoot.2,
    DLK.fourCycle_of_constituents
      (DLK.constituents_of_projectiveTables characters.toCuspidal.toSpanning.toTables.toResidual.toTables)⟩

/-- The single-variable, two-variable, moving-root, and four-cycle estimates
in the normalization of the manuscript. -/
theorem section15_estimates_of_literature
    (curves : Target.MovingTrace.LiteratureCurves) (characters : DLK.OrdinaryCuspidalTable) :
    Target.Weil ∧ Target.TwoVariable ∧ Target.MovingRoot ∧ Target.FourCycle :=
  ⟨curves.weil_and_movingRoot.1, curves.toTwoVariable, (character_estimates_of_literature curves characters).2⟩

end Sarkozy.RecordInduction.Selected
