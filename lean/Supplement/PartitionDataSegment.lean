module

public import Supplement.HistoricalCheckpoint
public import Supplement.PartitionDataProjection

/-! # Adding the exact anchor tables of adjacent token fragments -/

@[expose] public section

namespace Sarkozy.Supplement.PartitionData

open Sarkozy.Supplement.AnchorPrice

def addTables (left right : List (List ℕ)) : List (List ℕ) :=
  List.zipWith (List.zipWith Nat.add) left right

theorem projectedWeights_append (a : Basis) (xs ys : List HistogramRow) :
    projectedWeights a (xs ++ ys) =
      List.zipWith Nat.add (projectedWeights a xs) (projectedWeights a ys) := by
  simp only [projectedWeights, List.map_append, List.sum_append, List.zipWith_cons_cons,
    List.zipWith_nil_left]
  rfl

theorem projectedTables_append (bs : List Basis) (xs ys : List HistogramRow) :
    bs.map (fun b => projectedWeights b (xs ++ ys)) =
      addTables (bs.map (fun b => projectedWeights b xs)) (bs.map (fun b => projectedWeights b ys)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, addTables, List.zipWith_cons_cons, projectedWeights_append]
    exact congrArg _ (by simpa only [projectedWeights_append, addTables] using ih)

end Sarkozy.Supplement.PartitionData
