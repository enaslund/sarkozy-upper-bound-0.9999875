module

public import Supplement.SelectedUpperRowDoubleEdges
public import Supplement.SelectedUpperRectangleCount

/-! A finite list covering the canonical two-edge partition of the 24 ordinary crossing edges. -/
@[expose] public section
open scoped BigOperators
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.DoubleE.Classes

open Finset Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.JointRows

abbrev Edge := Fin 6 × Fin 6
abbrev Datum := Finset Edge × Finset Edge
abbrev E := Coll.pairSet sign

def rank (e : Edge) : ℕ := 6*e.2.val+e.1.val

theorem rank_injective : Function.Injective rank := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  change 6*b.val+a.val=6*d.val+c.val at h
  exact Prod.ext (Fin.ext (show a.val=c.val by omega)) (Fin.ext (show b.val=d.val by omega))

structure Record where
  dat : Datum
  fst : Edge
  snd : Edge
deriving DecidableEq

def Record.w (R : Record) := ![R.fst,R.snd]

def lists (e : Edge) : Finset Record :=
  let paired := (CompressedSize.partners rank E e).biUnion fun f =>
    (con E e f).powerset.image fun T => ⟨datumA rank E T e f,e,f⟩
  let arms := ((rowArms E e) ×ˢ (colArms E e)).image fun u => ⟨datumB rank E e u.1 u.2,u.1,u.2⟩
  (paired∪arms).filter fun R => Disjoint R.dat.1 R.dat.2

def candidates : Finset Record := E.biUnion lists

theorem allocation (d : Datum) (hd : d∈compressedPartition rank E) :
    ∃ R∈candidates, R.dat=d ∧ IsWitness E d.1 d.2 R.w := by
  classical
  have hcd := (isExactPartition_compressedPartition rank rank_injective.injOn).1 d hd
  obtain ⟨S,hS,hsd⟩ := mem_image.mp hd
  have hs := compressedDatum_spec rank E (mem_nonstars.mp hS).2
  rw [hsd] at hs
  have hSE := (mem_nonstars.mp hS).1
  obtain ⟨e,he,hcase⟩ := hs
  rcases hcase with ⟨f,hf,hdA⟩ | ⟨_,a,b,ha,hb,hdB⟩
  · have hfp := (mem_filter.mp hf.1)
    have hlt : rank e<rank f := lt_of_le_of_ne (he.2 f hfp.1) (fun h => hfp.2.1 (congrArg Prod.fst (rank_injective h)))
    let T := S∩con E e f
    have eq : datumA rank E T e f = d := by
      rw [hdA]
      unfold datumA T
      have hdiff : con E e f \ (S∩con E e f) = con E e f \ S := by ext g; simp
      rw [inter_assoc,inter_self,hdiff]
    let R : Record := ⟨datumA rank E T e f,e,f⟩
    refine ⟨R,mem_biUnion.mpr ⟨e,hSE he.1,mem_filter.mpr ⟨mem_union_left _ (mem_biUnion.mpr
      ⟨f,mem_filter.mpr ⟨hSE hfp.1,hlt,hfp.2⟩,mem_image.mpr ⟨T,mem_powerset.mpr inter_subset_right,rfl⟩⟩),?_⟩⟩,
      eq,?_⟩
    · change Disjoint (datumA rank E T e f).1 (datumA rank E T e f).2
      rw [eq]
      exact hcd.2.2
    · rw [←eq]
      exact isWitness_datumA rank E T hfp.2
  · let R : Record := ⟨datumB rank E e a b,a,b⟩
    have hA := mem_filter.mp ha.1
    have hB := mem_filter.mp hb.1
    refine ⟨R,mem_biUnion.mpr ⟨e,hSE he.1,mem_filter.mpr ⟨mem_union_right _ (mem_image.mpr
      ⟨(a,b),mem_product.mpr ⟨mem_filter.mpr ⟨hSE hA.1,hA.2⟩,mem_filter.mpr ⟨hSE hB.1,hB.2⟩⟩,rfl⟩),?_⟩⟩,
      hdB.symm,?_⟩
    · change Disjoint (datumB rank E e a b).1 (datumB rank E e a b).2
      rw [←hdB]; exact hcd.2.2
    · rw [hdB]; exact isWitness_datumB rank E ha.1 hb.1

def free (R : Record) := E \ (R.dat.1 ∪ R.dat.2)
def exposure (R : Record) :=
  ((free R).filter (fun e => e.1∈witV R.w)).card + ((free R).filter (fun e => e.2∈witW R.w)).card
def budget (R : Record) :=
  (if 4≤R.dat.1.card then 2 else 1)*2^(exposure R/2)*(if exposure R%2=0 then 1000 else 1415)

end Sarkozy.RecordInduction.UpperPrime.JointRows.DoubleE.Classes
