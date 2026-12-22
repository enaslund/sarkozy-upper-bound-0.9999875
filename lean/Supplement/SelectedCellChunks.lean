module

public import Supplement.SelectedCellPlan

/-! Each kernel calculation checks two consecutive segment rows. Combining
their Boolean proofs avoids evaluating a whole grid in one reduction. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected.StagePrice.Cells

/-- Concatenate a checked segment of the witness list with its checked suffix. -/
theorem all_after_chunk {α : Type} {xs : List α} {ok : α → Bool} {start n : ℕ}
    (chunk : ((xs.drop start).take n).all ok = true)
    (tail : (xs.drop (start+n)).all ok = true) : (xs.drop start).all ok = true := by
  calc
    (xs.drop start).all ok = (((xs.drop start).take n) ++ (xs.drop start).drop n).all ok :=
      congrArg (fun ys : List α => ys.all ok) (List.take_append_drop n _).symm
    _ = true := by rw [List.all_append,chunk,List.drop_drop,tail,Bool.true_and]

end Sarkozy.RecordInduction.Selected.StagePrice.Cells
