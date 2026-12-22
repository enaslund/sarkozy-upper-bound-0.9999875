module

public import Sarkozy.UpperCapsPaper.StarPivotCertificate
public import Mathlib.Data.List.Sublists

/-! # Exhaustive-sublist meaning of the pivot witness checker -/

@[expose] public section

namespace Sarkozy.UpperCapsPaper.StarPivot

/-- The signed value of one column in a pair of masks. -/
def columnSign (z : Signs) (j : Nat) : Int :=
  (if z.pos.testBit j then 1 else 0) - (if z.neg.testBit j then 1 else 0)

/-- Extending the support multiplies its column signs, including columns with zero product. -/
theorem extend_columnSign (a b : Signs) (j : Nat) :
    columnSign (extend a b) j = columnSign a j * columnSign b j := by
  simp only [columnSign, extend, Nat.testBit_and, Nat.testBit_or]
  cases a.pos.testBit j <;> cases a.neg.testBit j <;>
    cases b.pos.testBit j <;> cases b.neg.testBit j <;> decide

/-- The packed bits are the indicators of the entries +1 and -1 in the original row. -/
theorem rowSigns_bits (row : List Int) (j : Nat) :
    (rowSigns row).pos.testBit j = decide (row.getD j 0 = 1) ∧
    (rowSigns row).neg.testBit j = decide (row.getD j 0 = -1) := by
  induction row generalizing j with
  | nil => simp [rowSigns]
  | cons a row ih =>
    cases j with
    | zero =>
      simp only [rowSigns, List.foldr_cons, Nat.testBit_eq_decide_div_mod_eq,
        Nat.pow_zero, Nat.div_one, List.getD_cons_zero]
      split <;> split <;> simp_all
    | succ j =>
      change (2*(rowSigns row).pos + _).testBit (j+1) = _ ∧
             (2*(rowSigns row).neg + _).testBit (j+1) = _
      simp only [Nat.testBit_succ, List.getD_cons_succ]
      have halve (n : Nat) : (2*n+1)/2 = n := by omega
      split <;> split <;> simpa [halve] using ih j

/-- A support's signed coefficient is the sum of its column products. -/
theorem signedCoefficient (z : Signs) :
    (pop z.pos : Int) - (pop z.neg : Int) = ((List.range 36).map (columnSign z)).sum := by
  unfold pop
  generalize List.range 36 = l
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.countP_cons, List.countP_cons, List.map_cons, List.sum_cons]
    simp only [columnSign, Int.natCast_add] at *
    split <;> split <;> simp_all <;> omega

/-- Folding the included vertices gives the pointwise product used for that support. -/
theorem fold_columnSign (xs : List Signs) (z : Signs) (j : Nat) :
    columnSign (xs.foldl (fun b a => extend a b) z) j =
      (xs.map (columnSign · j)).prod * columnSign z j := by
  induction xs generalizing z with
  | nil => simp
  | cons a xs ih => simp [ih, extend_columnSign, Int.mul_assoc, Int.mul_left_comm]

private theorem add_zero (a : Group) : a.add Group.zero = a := by
  cases a; simp [Group.add, Group.zero]

private theorem zero_add (a : Group) : Group.zero.add a = a := by
  cases a; simp [Group.add, Group.zero]

private theorem add_assoc' (a b c : Group) : (a.add b).add c = a.add (b.add c) := by
  simp [Group.add, Nat.add_assoc]

def total {α : Type} (f : α → Group) (xs : List α) : Group :=
  xs.foldr (fun a acc => (f a).add acc) Group.zero

private theorem total_append {α : Type} (f : α → Group) (xs ys : List α) :
    total f (xs ++ ys) = (total f xs).add (total f ys) := by
  induction xs with
  | nil => simp [total, zero_add]
  | cons a xs ih =>
    change (f a).add (total f (xs ++ ys)) = ((f a).add (total f xs)).add (total f ys)
    rw [ih, add_assoc']

private theorem total_map {α β : Type} (f : β → Group) (g : α → β) (xs : List α) :
    total f (xs.map g) = total (fun a => f (g a)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (f (g a)).add (total f (xs.map g)) = (f (g a)).add _
    exact congrArg ((f (g a)).add ·) ih

private theorem contribution_empty (s : Nat) : contribution s ⟨0,0⟩ = Group.zero := by
  have h : pop 0 = 0 := by decide +kernel
  simp [contribution, h, Group.zero]

private theorem empty_groups (xs : List Signs) (s : Nat) :
    subsetGroups xs ⟨0,0⟩ s = Group.zero := by
  induction xs with
  | nil => exact contribution_empty s
  | cons a xs ih => simpa [subsetGroups, extend] using ih

/-- The pruned computation satisfies the unpruned include/exclude recursion. -/
theorem subsetGroups_cons (a : Signs) (xs : List Signs) (z : Signs) (s : Nat) :
    subsetGroups (a :: xs) z s =
      (subsetGroups xs z s).add (subsetGroups xs (extend a z) (s+1)) := by
  simp only [subsetGroups]
  split
  · rename_i h
    have hzero : extend a z = ⟨0,0⟩ := by
      cases he : extend a z with
      | mk p n => simp [he] at h; simp [h]
    rw [hzero, empty_groups, add_zero]
  · rfl

/-- Without pruning, include the pivot's signed columns and every sublist of the
previous vertices. Multiplicity is by vertex position, even for equal signed rows. -/
def exhaustiveGroups (xs : List Signs) (z : Signs) (s : Nat) : Group :=
  total (fun sub => contribution (s + sub.length) (sub.foldl (fun b a => extend a b) z))
    xs.sublists'

/-- The branch that prunes incompatible columns preserves each of the six pivot sums. -/
theorem subsetGroups_exhaustive (xs : List Signs) (z : Signs) (s : Nat) :
    subsetGroups xs z s = exhaustiveGroups xs z s := by
  induction xs generalizing z s with
  | nil => simp [subsetGroups, exhaustiveGroups, total, add_zero]
  | cons a xs ih =>
    unfold exhaustiveGroups
    rw [List.sublists'_cons, total_append, total_map]
    have hstep (sub : List Signs) : s + (a :: sub).length = (s+1) + sub.length := by
      simp [Nat.add_comm, Nat.add_left_comm]
    simp only [hstep, List.foldl_cons]
    change subsetGroups (a :: xs) z s =
      (exhaustiveGroups xs z s).add (exhaustiveGroups xs (extend a z) (s+1))
    rw [← ih, ← ih, subsetGroups_cons]

/-- The affine correction from all even subsets, including pairs, by column.
Zeros in a column multiply both products by one. -/
def evenCorrection (t : List (List Int)) : Int :=
  ((List.range 36).map fun j =>
    let col := t.map fun row => row.getD j 0
    ((col.map (fun a => 1+a)).prod + (col.map (fun a => 1-a)).prod) / 2 - 1).sum

open Sarkozy.SpectralD.Root

theorem even_corrections : evenCorrection LL20_sigTable = -36 ∧
    evenCorrection LL22_sigTable = -36 := by decide +kernel

end Sarkozy.UpperCapsPaper.StarPivot
