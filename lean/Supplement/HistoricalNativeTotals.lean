module

public import Supplement.HistoricalNativeBases
public import Std.Data.HashMap.Basic

/-! The archive reader accumulates 24 rows of six nonnegative integer
prices. Each profile updates its own witness-size and parity column once
at each anchor. HistoricalNativeGrid proves the value of every cell. -/
@[expose] public section
namespace Sarkozy.F3Kernel.Executable.Archive

abbrev ProfileKey := Nat × Nat × Nat
abbrev ProfileCounts := Std.HashMap ProfileKey Nat
abbrev Grid := Array (Array Nat)
abbrev Entry := ProfileKey × Nat

def bucket (k : ProfileKey) := 2*(k.1-2)+k.2.1%2
def charge (a : Basis) (v : Entry) : Nat :=
  v.2*(⟨v.1.1,v.1.2.1,v.1.2.2⟩ : HistogramRow).numerator a.base

def bump (fs : Array Basis) (v : Entry) (grid : Grid) (j : Nat) :=
  grid.modify j (fun r => r.modify (bucket v.1) (·+charge fs[j]! v))

def addAnchors (fs : Array Basis) (grid : Grid) (v : Entry) :=
  (List.range fs.size).foldl (bump fs v) grid

def gridTotals (fs : List Basis) (h : ProfileCounts) : Grid :=
  h.toList.foldl (addAnchors fs.toArray) (Array.replicate fs.length (Array.replicate 6 0))

end Sarkozy.F3Kernel.Executable.Archive
