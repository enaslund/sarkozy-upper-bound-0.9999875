module

public import Supplement.SelectedUpperFEGeometry
public import Sarkozy.F3Kernel.Components

/-! A partition of all FE22 nonstar monomials into 66 disjoint cylinders.
Each row gives the present and absent edge masks, two witness edges, the
two vertex-cover masks, the exposure, and an integer ceiling for twice
the square root of the power of two contributed by the exposure.
Edge and site positions are zero-based. -/
@[expose] public section

namespace Sarkozy.RecordInduction.UpperPrime.FE.Certificate

open Finset Sarkozy.Labellings Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.SpectralD

abbrev Site := D.cut.Half
abbrev Edge := Site × Site
abbrev Row := Fin 66

def site (i : Fin 9) : Site :=
  ⟨(⟨i.val / 3,by omega⟩,⟨i.val % 3,by omega⟩,0), (BlockAdapter.mem_upHalf _ _ _).mpr rfl⟩

def edgeList : Vector (Fin 9 × Fin 9) 12 :=
  #v[(6,2), (1,6), (6,1), (2,6), (8,1), (7,2),
    (2,7), (0,7), (1,8), (0,8), (8,0), (7,0)]

def edge (j : Fin 12) : Edge := (site (edgeList[j].1),site (edgeList[j].2))
def allEdges : Finset Edge := univ.image edge
def edges (mask : ℕ) : Finset Edge := (univ.filter (fun i : Fin 12 => mask.testBit i.val)).image edge
def sites (mask : ℕ) : Finset Site := (univ.filter (fun i : Fin 9 => mask.testBit i.val)).image site

structure Data where
  present : ℕ
  absent : ℕ
  first : Fin 12
  second : Fin 12
  leftCover : ℕ
  rightCover : ℕ
  exposed : ℕ
  twicePrice : ℕ

def table : Vector Data 66 :=
  #v[⟨37,4058,2,5,0,0,0,2⟩, ⟨3,0,0,1,133,259,8,32⟩,
    ⟨9,2,0,3,385,387,8,32⟩, ⟨17,14,0,4,128,385,4,8⟩,
    ⟨21,10,0,4,128,385,4,8⟩, ⟨65,26,0,6,385,258,6,16⟩,
    ⟨129,90,0,7,384,258,6,16⟩, ⟨257,218,0,8,385,2,6,16⟩,
    ⟨513,474,0,9,384,2,5,12⟩, ⟨1025,986,0,10,128,2,3,6⟩,
    ⟨2049,2042,0,11,0,2,1,3⟩, ⟨2081,2010,0,11,0,2,1,3⟩,
    ⟨266,3829,8,3,0,0,0,2⟩, ⟨6,1,1,2,389,385,8,32⟩,
    ⟨18,5,1,4,132,385,6,16⟩, ⟨34,21,1,5,5,257,6,16⟩,
    ⟨66,61,1,6,1,257,3,6⟩, ⟨74,53,1,6,1,257,3,6⟩,
    ⟨130,117,1,7,4,257,4,8⟩, ⟨514,501,1,9,4,1,2,4⟩,
    ⟨770,245,1,9,4,1,2,4⟩, ⟨1026,757,1,10,132,256,5,12⟩,
    ⟨2050,1781,1,11,4,256,4,8⟩, ⟨12,3,2,3,387,129,6,16⟩,
    ⟨36,11,2,5,256,385,4,8⟩, ⟨68,43,2,6,387,0,5,12⟩,
    ⟨132,107,2,7,384,256,5,12⟩, ⟨260,235,2,8,385,0,5,12⟩,
    ⟨516,491,2,9,384,0,4,8⟩, ⟨1028,1019,2,10,128,0,1,3⟩,
    ⟨1044,1003,2,10,128,0,1,3⟩, ⟨2052,2027,2,11,256,0,1,3⟩,
    ⟨24,7,3,4,128,385,5,12⟩, ⟨40,23,3,5,258,385,5,12⟩,
    ⟨136,119,3,7,2,257,2,4⟩, ⟨200,55,3,7,2,257,2,4⟩,
    ⟨264,183,3,8,1,129,3,6⟩, ⟨520,439,3,9,0,129,2,4⟩,
    ⟨1032,951,3,10,128,128,4,8⟩, ⟨2056,1975,3,11,0,128,3,6⟩,
    ⟨48,15,4,5,0,385,4,8⟩, ⟨80,47,4,6,3,1,5,12⟩,
    ⟨144,111,4,7,0,257,5,12⟩, ⟨272,239,4,8,129,1,6,16⟩,
    ⟨528,495,4,9,0,1,4,8⟩, ⟨2064,2031,4,11,0,0,0,2⟩,
    ⟨3088,1007,4,11,0,0,0,2⟩, ⟨96,31,5,6,259,257,6,16⟩,
    ⟨160,95,5,7,2,257,5,12⟩, ⟨288,223,5,8,1,1,4,8⟩,
    ⟨544,479,5,9,0,1,3,6⟩, ⟨1056,3039,5,10,0,0,0,2⟩,
    ⟨3104,991,5,10,0,0,0,2⟩, ⟨320,63,6,8,385,0,4,8⟩,
    ⟨576,447,6,9,0,1,2,4⟩, ⟨704,319,6,9,0,1,2,4⟩,
    ⟨1088,831,6,10,129,0,5,12⟩, ⟨2112,1855,6,11,1,0,4,8⟩,
    ⟨384,639,7,8,0,1,2,4⟩, ⟨896,127,7,8,0,1,2,4⟩,
    ⟨1152,383,7,10,128,256,6,16⟩, ⟨2176,1407,7,11,0,256,4,8⟩,
    ⟨1280,255,8,10,129,0,5,12⟩, ⟨2304,1279,8,11,1,0,3,6⟩,
    ⟨1536,511,9,10,128,0,4,8⟩, ⟨2560,1535,9,11,0,0,2,4⟩]

def P (i : Row) := edges table[i].present
def A (i : Row) := edges table[i].absent
def W (i : Row) : Fin 2 → Edge := ![edge table[i].first,edge table[i].second]
def X (i : Row) := sites table[i].leftCover
def Y (i : Row) := sites table[i].rightCover
def free (i : Row) := allEdges \ (P i ∪ A i)
def family (i : Row) := cls allEdges (P i) (A i)

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

theorem cross_eq : D.crossPairs = allEdges := by
  rw [crossPairs_eq_edgeCrossPairs D (twoLayerEdge typeF typeE) (by
    intro u v
    exact mem_twoLayerGraph _ _ PartV.FType.F.rel_proper PartV.FType.E.rel_proper (u,v))]
  decide +kernel

theorem price : ∑ i : Row, table[i].twicePrice ≤ 610 := by decide +kernel

theorem data_checks : ∀ i : Row, P i ⊆ allEdges ∧ A i ⊆ allEdges ∧ Disjoint (P i) (A i) := by decide +kernel

theorem witness_checks : ∀ i : Row, (∀ j, W i j ∈ P i) ∧
    (∀ a b, (W i a).1 = (W i b).1 → a=b) ∧ (∀ a b, (W i a).2 = (W i b).2 → a=b) ∧
    (∀ e ∈ allEdges, (∃ a, (W i a).1=e.1) → (∃ b, (W i b).2=e.2) → e ∈ P i ∨ e ∈ A i) := by decide +kernel

theorem cover_checks : ∀ i : Row, (∀ a, (W i a).1 ∉ X i) ∧ (∀ b, (W i b).2 ∉ Y i) ∧
    (∀ e ∈ P i ∪ free i, ¬((∃ a, (W i a).1=e.1) ∧ (∃ b, (W i b).2=e.2)) →
      e.1 ∈ X i ∨ e.2 ∈ Y i) := by decide +kernel

theorem cost_checks : ∀ i : Row,
    cmpEx D.halfGraph (free i) (witV (W i)) (witW (W i)) (X i) (Y i) ≤ table[i].exposed ∧
    4*2^table[i].exposed ≤ table[i].twicePrice^2 := by decide +kernel

theorem rectangle_checks : ∀ i : Row, ∃ b : Fin 3,
    witnessIdx (P i) (W i) = F3Kernel.Components.rectangle 2 (2*b.val) := by decide +kernel

theorem mass : ∑ i : Row, 2^(free i).card = 4071 := by decide +kernel

theorem stars_count : 1 + allEdges.card +
    ∑ j : Site, (2 ^ rowDeg allEdges j-1-rowDeg allEdges j) +
    ∑ k : Site, (2 ^ colDeg allEdges k-1-colDeg allEdges k) = 25 := by decide +kernel

theorem conflicts : ∀ i j : Row, i ≠ j → ∃ k : Fin 12,
    (table[i].present.testBit k ∧ table[j].absent.testBit k) ∨
    (table[j].present.testBit k ∧ table[i].absent.testBit k) := by decide +kernel

end Sarkozy.RecordInduction.UpperPrime.FE.Certificate
