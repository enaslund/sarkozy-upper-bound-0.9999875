module

public import Supplement.SelectedRestorationCensusList

/-! Integer replay for all 58,905 quartics at both published anchors. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Restoration.Census

def sign (final : Bool) (q : Quartet) : Ordering :=
  if lowerNegative final q then .lt else if upperPositive final q then .gt else .eq

def counts (tags : List Ordering) : ℕ × ℕ × ℕ :=
  tags.foldl (fun acc t => match t with
    | .lt => (acc.1+1,acc.2.1,acc.2.2)
    | .eq => (acc.1,acc.2.1+1,acc.2.2)
    | .gt => (acc.1,acc.2.1,acc.2.2+1)) (0,0,0)

theorem counts_spec (tags : List Ordering) :
    counts tags = (tags.count .lt,tags.count .eq,tags.count .gt) := by
  unfold counts
  have h (xs : List Ordering) (k : ℕ × ℕ × ℕ) :
      xs.foldl (fun acc t => match t with
        | .lt => (acc.1+1,acc.2.1,acc.2.2)
        | .eq => (acc.1,acc.2.1+1,acc.2.2)
        | .gt => (acc.1,acc.2.1,acc.2.2+1)) k =
        (k.1+xs.count .lt,k.2.1+xs.count .eq,k.2.2+xs.count .gt) := by
    induction xs generalizing k with
    | nil => simp
    | cons a xs ih => cases a <;> simp [List.foldl_cons,ih,Nat.add_right_comm] <;> omega
  rw [h]
  simp

def addCounts (a b : ℕ × ℕ × ℕ) := (a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)

theorem counts_append (s t : List Ordering) : counts (s++t) = addCounts (counts s) (counts t) := by
  simp only [counts_spec,List.count_append,addCounts]

def rowCounts (final : Bool) (a : Fin 33) := counts ((quarticsAt a).map (sign final))

def pairCounts (final : Bool) (a b : Fin 33) :=
  counts ((pairs (after b) after).map fun cd => sign final (a,b,cd))

theorem row_from_pairs (final : Bool) (a : Fin 33) :
    rowCounts final a = (after a).foldr (fun b r => addCounts (pairCounts final a b) r) (0,0,0) := by
  have h (xs : List (Fin 33)) : counts ((pairs xs (fun b => pairs (after b) after)).map
      (fun bcd => sign final (a,bcd))) =
      xs.foldr (fun b r => addCounts (pairCounts final a b) r) (0,0,0) := by
    induction xs with
    | nil => rfl
    | cons b bs ih =>
      change counts ((((pairs (after b) after).map (Prod.mk b) ++
        pairs bs (fun z => pairs (after z) after)).map (fun bcd => sign final (a,bcd)))) = _
      simp only [List.map_append,counts_append,List.map_map,ih,List.foldr_cons,pairCounts,Function.comp_def]
  simpa only [rowCounts,quarticsAt,List.map_map,Function.comp_def] using h (after a)

theorem counts_pieces (final : Bool) : counts (quartics.map (sign final)) =
    (List.finRange 33).foldr (fun a r => addCounts (rowCounts final a) r) (0,0,0) := by
  have h (xs : List (Fin 33)) : counts ((xs.flatMap quarticsAt).map (sign final)) =
      xs.foldr (fun a r => addCounts (rowCounts final a) r) (0,0,0) := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp only [List.flatMap_cons,List.map_append,counts_append,ih,List.foldr_cons,rowCounts]
  exact h _

end Sarkozy.RecordInduction.Selected.Restoration.Census
