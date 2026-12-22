module

public import Supplement.SelectedUpperRowOrdinaryLayerFeatures

/-! The support of all singleton features is a union of at most six pin cells.
At each field value, one object from each of the two three-cycles can contribute. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Mask
open Finset Sarkozy.Labellings Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.ExtractionK
variable {p : ℕ} [Fact p.Prime]
def obj (i : I) : Fin 6 := ⟨group i,by unfold group;omega⟩
def rep (j : Fin 6) : I := ⟨2*j.val,by omega⟩

theorem same {b : Flat p} (i : I) : A b i=A b (rep (obj i)) := by
  have h : ∀i k,pinSign k i=pinSign k (rep (obj i)) := by decide +kernel
  have pinsEq : pins b i=pins b (rep (obj i)) := by
    funext t;unfold pins PinnedSites.extra
    exact sum_congr rfl fun k _=>congrArg (fun z : ℤ=>if b k=t then z else 0) (h i k)
  ext t;simp only [A,pinAllowed,mem_filter,mem_univ,true_and,pinsEq]

def region (b : Flat p) : Finset (ZMod p) := univ.biUnion fun j=>A b (rep j)

theorem mem_region {b : Flat p} {i : I} {t : ZMod p} (ht : t∈A b i) : t∈region b :=
  mem_biUnion.mpr ⟨obj i,mem_univ _,(same (b:=b) i) ▸ ht⟩

theorem region_outside {b : Flat p} {t : ZMod p} (h : t∈region b) : t∉M b := by
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
  exact (mem_filter.mp hj).2.1

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Mask
