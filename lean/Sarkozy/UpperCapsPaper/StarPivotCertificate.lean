module

public import Sarkozy.SpectralD.RootTableData
public import Mathlib.Data.Rat.Defs

/-!
# The pivot witnesses of Certificate 27.9

In the class-three root cuts the signed coefficient of a support is the sum, over
all columns, of the products of their signs on that support. The two masks keep
exactly the columns whose products are +1 and -1. Including a new row intersects
the masks with its positive and negative entries, multiplying signs. An empty
intersection prunes only extensions whose coefficient is identically zero.
-/

@[expose] public section

namespace Sarkozy.UpperCapsPaper.StarPivot

/-- Columns whose product on the current support has each of the two signs. -/
structure Signs where
  pos : Nat
  neg : Nat
  deriving DecidableEq

/-- Signed column masks of one row, with column zero in the least significant bit. -/
def rowSigns (row : List Int) : Signs :=
  row.foldr (fun s v => ⟨2 * v.pos + (if s = 1 then 1 else 0),
                         2 * v.neg + (if s = -1 then 1 else 0)⟩) ⟨0, 0⟩

def extend (a b : Signs) : Signs :=
  ⟨(a.pos &&& b.pos) ||| (a.neg &&& b.neg), (a.pos &&& b.neg) ||| (a.neg &&& b.pos)⟩

/-- Count the participating columns by their actual 36 bit positions. -/
def pop (a : Nat) : Nat := (List.range 36).countP a.testBit

/-- The six sums in the ordered-star estimate. -/
structure Group where
  a : Nat
  l : Nat
  u : Nat
  v : Nat
  w : Nat
  x : Nat
  deriving DecidableEq, Repr

def Group.zero : Group := ⟨0, 0, 0, 0, 0, 0⟩

def Group.add (g h : Group) : Group :=
  ⟨g.a+h.a, g.l+h.l, g.u+h.u, g.v+h.v, g.w+h.w, g.x+h.x⟩

/-- Contribution of a support of size s+1, with its greatest vertex fixed. -/
def contribution (s : Nat) (z : Signs) : Group :=
  if s < 2 then Group.zero else
    let plus := pop z.pos
    let minus := pop z.neg
    let b := (plus - minus) + (minus - plus)
    let h := 2 * (s / 2)
    ⟨b*b, b, b*h, b*(s-1)*h, b*s, b*s*s⟩

/-- Sum contributions of all subsets of the earlier rows appended to the pivot.
The two branches omit and include the next row, respectively. -/
def subsetGroups : List Signs → Signs → Nat → Group
  | [], z, s => contribution s z
  | g :: gs, z, s =>
    let u := extend g z
    let without := subsetGroups gs z s
    if u.pos = 0 && u.neg = 0 then without
    else without.add (subsetGroups gs u (s+1))

/-- Index in each cut is the paper's lexicographic half-vertex index. -/
def LL20_normOrder : List Nat :=
  [11, 1, 28, 34, 6, 31, 29, 0, 30, 10, 35, 7, 12, 24, 25, 5, 4, 26, 27, 8, 9, 3, 2, 33, 32, 16, 20, 17, 14, 21, 15, 22, 23, 13, 19, 18]

def LL22_normOrder : List Nat :=
  [26, 8, 12, 3, 27, 30, 32, 29, 9, 15, 6, 17, 11, 33, 18, 24, 14, 35, 20, 5, 2, 21, 23, 0, 22, 34, 1, 13, 25, 10, 4, 19, 28, 7, 16, 31]

/-- Each of the 36 indices occurs exactly once in each of the printed lists. -/
theorem norm_orders_permute : LL20_normOrder.length = 36 ∧ LL22_normOrder.length = 36 ∧
    ∀ i : Fin 36, LL20_normOrder.count i.val = 1 ∧ LL22_normOrder.count i.val = 1 := by
  decide +kernel

/-- All 36 vertices have total degree 20. The internal degree removes the cross neighbours. -/
def degree (table : List (List Int)) (i : Nat) : Nat :=
  20 - ((table.getD i []).countP (· != 0))

/-- The two cuts have degrees 10 or 8. Within each degree take increasing vertex index. -/
def meanOrder (table : List (List Int)) : List Nat :=
  [10, 8].flatMap fun d => (List.range 36).filter fun i => degree table i == d

theorem root_degrees : ∀ i : Fin 36,
    (degree Sarkozy.SpectralD.Root.LL20_sigTable i = 10 ∨
     degree Sarkozy.SpectralD.Root.LL20_sigTable i = 8) ∧
    degree Sarkozy.SpectralD.Root.LL22_sigTable i = 10 := by decide +kernel

/-- The ordered-star group at the kth position of the permutation. -/
def pivotGroupAt (table : List (List Int)) (order : List Nat) (k : Nat) : Group :=
  let signs := table.map rowSigns
  let rows := order.map (fun i => signs.getD i ⟨0, 0⟩)
  subsetGroups (rows.take k).reverse (rows.getD k ⟨0, 0⟩) 0

open Sarkozy.SpectralD.Root

/-- The very first pivots already distinguish the two orders on LL20. -/
theorem LL20_orders_first : LL20_normOrder.take 4 = [11, 1, 28, 34] ∧
    (meanOrder LL20_sigTable).take 4 = [0, 1, 2, 3] := by decide +kernel

end Sarkozy.UpperCapsPaper.StarPivot
