module

public import Supplement.PhysicalUpperLineSwapGeometry
public import Sarkozy.UpperReference.ObservedCaps

/-! The dense merge laws of §26a. Number sites by matching coordinate
first, then by chamber position. The first twelve sites are the two
observed rows for either LR or RL. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge
open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperComparison Sarkozy.Labellings Rename
abbrev I := Fin 18

def l (i : I) : ZMod 6 := ((i.val % 6 : ℕ) : ZMod 6)
def m (i : I) : Fin 3 := ⟨i.val/6,by have := i.isLt;omega⟩
def site : (s : Bool) → I → Sites (LineSwap.state s).1.field (LineSwap.state s).2.field
  | false,i => (l i,m i)
  | true,i => (m i,l i)

theorem chart (s : Bool) : Function.Bijective (site s) := by
  cases s <;> constructor <;> dsimp only [Function.Injective,Function.Surjective] <;>
    dsimp only [site,LineSwap.state,PType.field,FType.Obj,Sites] <;> decide +kernel

def vertex (s : Bool) (i : I) (k : Fin 2) := ((site s i).1,(site s i).2,k)

def edge (s : Bool) (i j : I) := twoLayerEdge (LineSwap.state s).1.field.rel (LineSwap.state s).2.field.rel
  (vertex s i 0) (vertex s j 1)

def original (s : Bool) (i j : I) : ℚ := if edge s i j then 1 else if edge s j i then -1 else 0

/-- The EL law retains the twelve-query construction used for the paper's two RL records. -/
def query (s : Bool) (i j : I) : Bool :=
  if s then m i=0 && m j≠2 && l j=chamberRotation (l i)
  else l i=0 && l j=2 && m i≠2 && m j≠2 && !(m i=1 && m j=1)

def six (s : Bool) (i j : I) : Bool :=
  query s i j && (!s || m j=0)

set_option maxRecDepth 100000 in
theorem six_queries (s : Bool) : ∀ φ : pattern (LineSwap.state s),
    upperFate (ordinary (LineSwap.state s) φ)=.changed → ∀ i j,
    six s i j = decide (∃ k : Chamber,endAt (LineSwap.state s) φ false k=vertex s i 0 ∧
      endAt (LineSwap.state s) φ true k=vertex s j 1) := by
  cases s <;> dsimp only [site,LineSwap.state,PType.Pat,PType.pat,PType.field,FType.Obj,pattern] <;> decide +kernel

theorem observed (s : Bool) : ∀ φ : pattern (LineSwap.state s),∀ i : I,
    (i.val<12) ↔ ∃ u v : Chamber,site s i=((LineSwap.state s).1.pat φ.1 u,(LineSwap.state s).2.pat φ.2 v) := by
  cases s <;> dsimp only [site,LineSwap.state,PType.Pat,PType.pat,PType.field,FType.Obj,pattern] <;> decide +kernel

def added (s : Bool) (i j : I) := query s i j && !edge s i j

def rowTouched (s : Bool) (i : I) := (List.finRange 18).any (added s i)
def colTouched (s : Bool) (j : I) := (List.finRange 18).any (fun i => added s i j)

def softened (s : Bool) (β βt : ℚ) (i j : I) : ℚ :=
  if query s i j then 1
  else original s i j*(if rowTouched s i || colTouched s j then β
    else if rowTouched s j || colTouched s i then βt else 1)

theorem no_conflicts : ∀ s i j,query s i j=true → edge s j i=false := by decide +kernel

def isRL (variant : Fin 3) : Bool := variant=2

def beta (v : Fin 3) (a : Fin 4) : ℚ := if isRL v then 7/10 else ![0,1/5,2/5,1] a
def transposeBeta (v : Fin 3) : ℚ := if isRL v then 2/5 else 1

def weight (v : Fin 3) : Fin 4 → ℚ :=
  ![![1/5,1/5,1/10,1/2],![290450/1000000,1/1000000,233954/1000000,475595/1000000],![1,0,0,0]] v

theorem weights : ∀ v,(∑ a,weight v a)=1 ∧ ∀ a,0≤weight v a := by decide +kernel

def cap (v : Fin 3) (visible skew : Bool) : ℚ :=
  if visible then (if skew then ![1.032944,1.033383,1.356555] else ![1.012148,1.012050,1.503700]) v
  else (if skew then ![1.712498,1.711273,2.080000] else ![1.722417,1.723080,2.970000]) v

end Sarkozy.RecordInduction.UpperRepair.DenseMerge
