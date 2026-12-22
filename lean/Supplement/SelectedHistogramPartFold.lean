module

public import Supplement.SelectedHistogramReplay

/-! Replay greedy prices across count bins, carrying the head and used weight
of the unfinished block. Compare the result on its finite support. -/

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.PartFold

open Sarkozy.PartV Sarkozy.PartVLaws

structure Carry where
  first : Option ℕ
  used : ℕ
  deriving DecidableEq

structure State where
  carry : Carry
  closed : List Entry
  deriving DecidableEq

def price (c : Carry) : Entry :=
  ((2^16*c.used) ⌈/⌉ integerBudget,weight 2 (c.first.getD 0),weight 3 (c.first.getD 0))

def step (w : ℕ) (s : State) (p : ℕ) : State :=
  if s.carry.used+w ≤ integerBudget then
    ⟨⟨some (s.carry.first.getD p),s.carry.used+w⟩,s.closed⟩
  else ⟨⟨some p,w⟩,price s.carry :: s.closed⟩

def finish (s : State) : List Entry := s.closed.reverse ++ [price s.carry]

def empty : Carry := ⟨none,0⟩

private def current (u : ℕ → ℕ) (cur : List ℕ) : Carry := ⟨cur.getLast?,blockU u cur⟩

private theorem price_current (u : ℕ → ℕ) (cur : List ℕ) :
    price (current u cur) = blockEntry u cur.reverse := by
  simp [price,current,blockEntry,bucket,blockU]

private theorem step_current (u : ℕ → ℕ) (cur : List ℕ) (p : ℕ) (done : List Entry) :
    step (u p) ⟨current u cur,done⟩ p =
      if blockU u cur + u p ≤ integerBudget then ⟨current u (p::cur),done⟩
      else ⟨current u [p],blockEntry u cur.reverse :: done⟩ := by
  unfold step
  change (if blockU u cur + u p ≤ integerBudget then _ else _) = _
  split <;> simp [current,blockU,List.getLast?_cons,Nat.add_comm,← price_current]

private theorem fold_correct (u : ℕ → ℕ) (xs cur : List ℕ) (done : List Entry) :
    finish (xs.foldl (fun s p => step (u p) s p) ⟨current u cur,done⟩) =
      done.reverse ++ (greedyAux u integerBudget xs cur (blockU u cur)).map (blockEntry u) := by
  induction xs generalizing cur done with
  | nil => simp [finish,greedyAux,price_current]
  | cons p ps ih =>
    rw [List.foldl_cons,step_current,greedyAux]
    split
    · simpa only [blockU,List.map_cons,List.sum_cons,Nat.add_comm] using ih (p::cur) done
    · simpa [blockU,List.append_assoc] using ih [p] (blockEntry u cur.reverse :: done)

/-- This scan produces exactly the original greedy entries, including the final block. -/
theorem entries_eq (u : ℕ → ℕ) (k : ℕ) : entries u k =
    finish ((primeList k).foldl (fun s p => step (u p) s p) ⟨empty,[]⟩) := by
  simpa only [current,blockU,List.map_nil,List.sum_nil,List.getLast?_nil,empty,entries,greedyBlocks,
    List.reverse_nil,List.nil_append] using (fold_correct u (primeList k) [] []).symm

def withPast (s : State) (past : List Entry) : State := ⟨s.carry,s.closed ++ past⟩

private theorem step_withPast (w p : ℕ) (s : State) (past : List Entry) :
    step w (withPast s past) p = withPast (step w s p) past := by
  unfold step withPast
  split <;> rfl

private theorem fold_withPast (w : ℕ) (xs : List ℕ) (s : State) (past : List Entry) :
    xs.foldl (step w) (withPast s past) = withPast (xs.foldl (step w) s) past := by
  induction xs generalizing s with
  | nil => rfl
  | cons p ps ih => rw [List.foldl_cons,List.foldl_cons,step_withPast,ih]

private theorem fold_const (u : ℕ → ℕ) (w : ℕ) (xs : List ℕ) (s : State)
    (h : ∀ p ∈ xs, u p = w) : xs.foldl (fun t p => step (u p) t p) s = xs.foldl (step w) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons p xs ih =>
    rw [List.foldl_cons,List.foldl_cons,h _ List.mem_cons_self]
    exact ih _ fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- Checked bin transitions compose without restarting a block at the boundary. -/
theorem fold_bins (u : ℕ → ℕ) (labels : ℕ → List ℕ) (w : ℕ → ℕ)
    (carry : ℕ → Carry) (closed : ℕ → List Entry) (stop : ℕ)
    (hw : ∀ j < stop, ∀ p ∈ labels j, u p = w j)
    (hc : ∀ j < stop, (labels j).foldl (step (w j)) ⟨carry j,[]⟩ =
      ⟨carry (j+1),(closed j).reverse⟩) (i n : ℕ) (h : i+n ≤ stop) (past : List Entry) :
    ((List.range' i n).flatMap labels).foldl (fun t p => step (u p) t p) ⟨carry i,past⟩ =
      ⟨carry (i+n),((List.range' i n).flatMap closed).reverse ++ past⟩ := by
  induction n generalizing i past with
  | zero => simp
  | succ n ih =>
    have hi : i < stop := by omega
    have ht := fold_withPast (w i) (labels i) ⟨carry i,[]⟩ past
    rw [hc i hi] at ht
    simp only [withPast,List.nil_append] at ht
    rw [List.range'_succ,List.flatMap_cons,List.foldl_append,fold_const u (w i) _ _ (hw i hi),ht,
      ih (i+1) (by omega)]
    simp [Nat.add_comm,Nat.add_left_comm,List.append_assoc]

/-- Insert a block's two prices into the ordered sparse histogram. -/
def insert (e : Entry) : List Entry → List Entry
  | [] => [e]
  | t::ts => if e.1 < t.1 then e::t::ts else if e.1 = t.1 then
      (e.1,e.2.1+t.2.1,e.2.2+t.2.2)::ts else t::insert e ts

def tally : List Entry → List Entry
  | [] => []
  | e::es => insert e (tally es)

private theorem sum_insert (e : Entry) (ts : List Entry) (d b : ℕ) :
    entrySum (insert e ts) d b = (if e.1 = b then wsel d e else 0) + entrySum ts d b := by
  induction ts with
  | nil => simp [insert,entrySum]
  | cons t ts ih =>
    rw [insert]
    split
    · simp [entrySum]
    split
    · rename_i he
      by_cases h : t.1 = b <;> by_cases hd : d = 2 <;> simp [entrySum,wsel,h,he,hd,Nat.add_assoc]
    · simpa only [entrySum,List.map_cons,List.sum_cons] using congrArg ((if t.1=b then wsel d t else 0) + ·) ih |>.trans (Nat.add_left_comm _ _ _)

theorem tally_sum (xs : List Entry) (d b : ℕ) : entrySum (tally xs) d b = entrySum xs d b := by
  induction xs with
  | nil => rfl
  | cons e es ih => rw [tally,sum_insert,ih]; rfl

theorem compare_of_tally {xs ys : List Entry} (h : tally xs = ys) (d : ℕ) :
    compareDegree xs ys d = true := by
  apply (compare_spec _ _ _).2
  intro b _
  rw [← h,tally_sum]

end Sarkozy.PaperNumbers.HistogramReplay.PartFold
