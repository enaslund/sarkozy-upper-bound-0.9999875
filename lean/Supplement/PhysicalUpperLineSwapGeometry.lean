module

public import Supplement.PhysicalUpperMergeMarginalsSelected

/-! An involution on the matching coordinate makes all six queries into old
directed edges for an LR or RL merge. The same involution on both layers
preserves the full field graph. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.LineSwap
open Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.F7Repair Sarkozy.Labellings Sarkozy.UpperComparison Rename

def state : Bool → PType × PType
  | false => (.L,.R)
  | true => (.R,.L)

def swapLE : Equiv.Perm (ZMod 6 × Fin 3) := (Equiv.refl _).prodCongr (Equiv.swap (0 : Fin 3) 2)
def swapEL : Equiv.Perm (Fin 3 × ZMod 6) := (Equiv.swap (0 : Fin 3) 2).prodCongr (Equiv.refl _)

def swapSite : (s : Bool) → Equiv.Perm (Sites (state s).1.field (state s).2.field)
  | false => swapLE
  | true => swapEL

def halfMap (s : Bool) (k : Fin 2) := if k=0 then Equiv.refl _ else swapSite s

theorem swap_twice (s : Bool) (x : Sites (state s).1.field (state s).2.field) :
    swapSite s (swapSite s x)=x := by
  revert x; cases s <;> dsimp only [state,PType.field,FType.Obj,Sites] <;> decide +kernel

set_option maxRecDepth 16000 in
theorem queries (s : Bool) : ∀ φ : pattern (state s),∀ j,
    twoLayerEdge (state s).1.field.rel (state s).2.field.rel
      (onLayers (halfMap s) (endAt (state s) φ false j))
      (onLayers (halfMap s) (endAt (state s) φ true j))=true := by
  cases s <;> dsimp only [state,pattern,PType.Pat] <;> decide +kernel

theorem simultaneous {L : Type} [Fintype L] [DecidableEq L] (s : Bool) (k : Fin 2) :
    IsAutomorphism (fieldGraph (state s).1.field (state s).2.field L) (onLayers fun _ => halfMap s k) := by
  apply auto_of_test
  rintro ⟨u,v,l⟩ ⟨x,y,m⟩
  change twoLayerEdge _ _ ((halfMap s k (u,v)).1,(halfMap s k (u,v)).2,()) ((halfMap s k (x,y)).1,(halfMap s k (x,y)).2,()) =
    twoLayerEdge _ _ (u,v,()) (x,y,())
  revert u v x y k
  cases s <;> dsimp only [state,PType.field,FType.Obj] <;> decide +kernel

variable {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ i,Fact (pr i).Prime]
    (hn : UpperNonempty pr) {s : Bool} (φ : pattern (state s))

noncomputable def layer : LayerLaw pr hn (state s) φ :=
  let D := (originalField pr hn (state s).1.field (state s).2.field).renamed pr hn (halfMap s) (simultaneous s)
  { law := D.law
    support := D.support
    translate := D.translate
    supported_queries := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := (map_weight_ne_zero _ _ _).mp hy
      exact fun j i => old_query pr hn (queries s φ j) x hx i }

theorem preserves : Preserves pr hn (ofLayer pr hn (layer pr hn φ)) :=
  preserves_renamed pr hn _ (preserves_original pr hn _ _) (halfMap s) (simultaneous s) (simultaneous s)

end Sarkozy.RecordInduction.UpperRepair.LineSwap
