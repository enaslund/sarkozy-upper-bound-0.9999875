module

public import Supplement.SelectedOrdinaryMarginalComplete
public import Supplement.SelectedUpperRowConditions

/-! Reconstruction of the selected prime upper estimates directly from the existing literature bounds. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.MiddleRange
open Sarkozy.PartV Sarkozy.BlockRows

theorem rows_of_literature (k : Fin 310) (weil : Target.Weil) (moving : Target.MovingRoot) : Rows k := by
  intro p _ h3 lo _ w _ b he
  exact OrdinaryLayer.Column.selected k lo h3 w weil moving (bandNonempty k lo w) b he

theorem prime_rows_of_literature (k : Fin 310) (TV : Target.TwoVariable) (weil : Target.Weil)
    (moving : Target.MovingRoot) : PrimeResidualRows k :=
  (rows_of_literature k weil moving).toPrimeResidualRows TV weil moving

end Sarkozy.RecordInduction.UpperPrime.JointRows.MiddleRange
