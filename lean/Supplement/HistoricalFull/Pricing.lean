module

public import Supplement.PartitionDataProjection

/-! Price each distinct leaf signature once at an anchor. A kernel-checked sorted
list of the dictionary indices fixes its multiplicity in the original leaf stream. -/

@[expose] public section

namespace Sarkozy.HistoricalFull

open Supplement.PartitionData Supplement.AnchorPrice

def readRow (dict : Array HistogramRow) (i : ℕ) : HistogramRow := dict[i]?.getD default

def insertIndex (i : ℕ) : List ℕ → List ℕ
  | [] => [i]
  | j::js => if i ≤ j then i::j::js else j::insertIndex i js

def sortIndices : List ℕ → List ℕ
  | [] => []
  | i::is => insertIndex i (sortIndices is)

private theorem insert_perm (i : ℕ) (l : List ℕ) : (i::l).Perm (insertIndex i l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons j js ih =>
    by_cases h : i ≤ j
    · simp [insertIndex, h]
    · simpa [insertIndex, h] using (List.Perm.swap j i js).trans (ih.cons j)

private theorem sort_perm (ids : List ℕ) : ids.Perm (sortIndices ids) := by
  induction ids with
  | nil => exact List.Perm.refl _
  | cons i l ih => exact (ih.cons i).trans (insert_perm i (sortIndices l))

def expandCounts (counts : List (ℕ × ℕ)) : List ℕ :=
  counts.flatMap fun (i,n) => List.replicate n i

noncomputable def countedPrices (a : Basis) (dict : Array HistogramRow)
    (counts : List (ℕ × ℕ)) : List ℕ :=
  let sum (k : ℕ) (odd : Bool) := (counts.map fun (i,n) =>
    n * (readRow dict i).contribution a.base k odd).sum
  [sum 2 false, sum 2 true, sum 3 false, sum 3 true, sum 4 false, sum 4 true]

private theorem sum_counts (f : ℕ → ℕ) (cs : List (ℕ × ℕ)) :
    ((expandCounts cs).map f).sum = (cs.map fun (i,n) => n*f i).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rcases c with ⟨i,n⟩
    simp [expandCounts, List.map_append, List.sum_append, List.map_replicate, ih,
      List.sum_replicate, List.flatMap_cons] at *

theorem prices_of_counts {dict : Array HistogramRow} {ids : List ℕ} {cs : List (ℕ × ℕ)}
    (order : sortIndices ids = expandCounts cs) (a : Basis) :
    projectedWeights a (ids.map (readRow dict)) = countedPrices a dict cs := by
  have perm : ids.Perm (expandCounts cs) := order ▸ sort_perm ids
  have h (k : ℕ) (o : Bool) :
      (((ids.map (readRow dict)).map fun r => r.contribution a.base k o).sum) =
        (cs.map fun (i,n) => n*(readRow dict i).contribution a.base k o).sum := by
    rw [List.map_map]
    exact ((perm.map _).sum_eq).trans (sum_counts _ cs)
  simp only [projectedWeights, countedPrices, h]

end Sarkozy.HistoricalFull
