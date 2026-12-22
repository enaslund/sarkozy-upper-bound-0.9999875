module

public import Supplement.SelectedOrdinaryCompressedPrices

/-! Separate each first-edge contribution to the two physical nonstar sums. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
open Finset Sarkozy.JointRows
abbrev physical (s : Bool) := Coll.pairSet (matrix s)
def groupSum (d : Bool) (e : Edge) := ∑b∈children (physical d) e,fee (physical d) (e,b)

theorem total_groups (d : Bool) : ∑c∈codes (physical d),fee (physical d) c=∑e∈physical d,groupSum d e := by
  classical
  have sep : (↑(physical d):Set Edge).PairwiseDisjoint fun e=>(children (physical d) e).image (e,·) := by
    intro i _ j _ ne;apply disjoint_left.mpr;intro x h1 h2
    obtain ⟨b,_,rfl⟩:=mem_image.mp h1
    obtain ⟨c,_,eq⟩:=mem_image.mp h2
    exact ne (congrArg Prod.fst eq).symm
  rw [codes,sum_biUnion sep]
  apply sum_congr rfl;intro e _
  exact sum_image (fun _ _ _ _ h=>congrArg Prod.snd h)

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
