module

public import Supplement.PhysicalUpperLineDenseInteger

/-! Count the common full and visible star dictionaries directly from
the old and softened adjacency matrices. Supports carried by hidden
centres are included when their leaves are all visible. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge
open Finset Nine.Soft
open scoped BigOperators

def neighbors (v : Fin 3) (t : Term) (i : Fin 18) : Finset (Fin 18) :=
  univ.filter fun j => integerVec v false t i j ≠ 0

def listingLR : List (Finset (Fin 18)) := [
  {0,2},
  {0,2,6},
  {0,2,6,8},
  {0,2,8},
  {0,2,12},
  {0,2,12,14},
  {0,2,14},
  {0,4},
  {0,4,6},
  {0,4,6,10},
  {0,4,10},
  {0,4,12},
  {0,4,12,16},
  {0,4,16},
  {0,6},
  {0,6,8},
  {0,6,10},
  {0,6,10,12},
  {0,6,10,12,16},
  {0,6,10,16},
  {0,6,12},
  {0,6,12,16},
  {0,6,16},
  {0,8},
  {0,10},
  {0,10,12},
  {0,10,12,16},
  {0,10,16},
  {0,12},
  {0,12,14},
  {0,12,16},
  {0,14},
  {0,16},
  {1,3},
  {1,3,7},
  {1,3,7,9},
  {1,3,9},
  {1,3,13},
  {1,3,13,15},
  {1,3,15},
  {1,5},
  {1,5,7},
  {1,5,7,11},
  {1,5,11},
  {1,5,13},
  {1,5,13,17},
  {1,5,17},
  {1,7},
  {1,7,9},
  {1,7,11},
  {1,9},
  {1,11},
  {1,13},
  {1,13,15},
  {1,13,17},
  {1,15},
  {1,17},
  {2,4},
  {2,4,8},
  {2,4,8,10},
  {2,4,10},
  {2,4,14},
  {2,4,14,16},
  {2,4,16},
  {2,6},
  {2,6,8},
  {2,8},
  {2,8,10},
  {2,8,10,14},
  {2,8,10,14,16},
  {2,8,10,16},
  {2,8,14},
  {2,8,14,16},
  {2,8,16},
  {2,10},
  {2,10,14},
  {2,10,14,16},
  {2,10,16},
  {2,12},
  {2,12,14},
  {2,14},
  {2,14,16},
  {2,16},
  {3,5},
  {3,5,9},
  {3,5,9,11},
  {3,5,11},
  {3,5,15},
  {3,5,15,17},
  {3,5,17},
  {3,7},
  {3,7,9},
  {3,9},
  {3,9,11},
  {3,11},
  {3,13},
  {3,13,15},
  {3,15},
  {3,15,17},
  {3,17},
  {4,6},
  {4,6,10},
  {4,8},
  {4,8,10},
  {4,10},
  {4,12},
  {4,12,16},
  {4,14},
  {4,14,16},
  {4,16},
  {5,7},
  {5,7,11},
  {5,9},
  {5,9,11},
  {5,11},
  {5,13},
  {5,13,17},
  {5,15},
  {5,15,17},
  {5,17},
  {6,8},
  {6,8,12},
  {6,8,12,14},
  {6,8,14},
  {6,10},
  {6,10,12},
  {6,10,12,16},
  {6,10,16},
  {6,12},
  {6,12,14},
  {6,12,16},
  {6,14},
  {6,16},
  {7,9},
  {7,9,13},
  {7,9,13,15},
  {7,9,15},
  {7,11},
  {7,11,13},
  {7,11,13,17},
  {7,11,17},
  {7,13},
  {7,13,15},
  {7,13,17},
  {7,15},
  {7,17},
  {8,10},
  {8,10,14},
  {8,10,14,16},
  {8,10,16},
  {8,12},
  {8,12,14},
  {8,14},
  {8,14,16},
  {8,16},
  {9,11},
  {9,11,15},
  {9,11,15,17},
  {9,11,17},
  {9,13},
  {9,13,15},
  {9,15},
  {9,15,17},
  {9,17},
  {10,12},
  {10,12,16},
  {10,14},
  {10,14,16},
  {10,16},
  {11,13},
  {11,13,17},
  {11,15},
  {11,15,17},
  {11,17},
  {12,14},
  {12,16},
  {13,15},
  {13,17},
  {14,16},
  {15,17}]

def listingRL : List (Finset (Fin 18)) := [
  {0,2},
  {0,2,6},
  {0,2,6,8},
  {0,2,8},
  {0,2,12},
  {0,2,12,14},
  {0,2,14},
  {0,4},
  {0,4,6},
  {0,4,6,10},
  {0,4,10},
  {0,4,12},
  {0,4,12,16},
  {0,4,16},
  {0,6},
  {0,6,8},
  {0,6,8,12},
  {0,6,8,12,14},
  {0,6,8,14},
  {0,6,10},
  {0,6,10,12},
  {0,6,10,12,16},
  {0,6,10,16},
  {0,6,12},
  {0,6,12,14},
  {0,6,12,16},
  {0,6,14},
  {0,6,16},
  {0,8},
  {0,8,12},
  {0,8,12,14},
  {0,8,14},
  {0,10},
  {0,10,12},
  {0,10,12,16},
  {0,10,16},
  {0,12},
  {0,12,14},
  {0,12,16},
  {0,14},
  {0,16},
  {1,3},
  {1,3,7},
  {1,3,7,9},
  {1,3,9},
  {1,3,13},
  {1,3,13,15},
  {1,3,15},
  {1,5},
  {1,5,7},
  {1,5,7,11},
  {1,5,11},
  {1,5,13},
  {1,5,13,17},
  {1,5,17},
  {1,7},
  {1,7,9},
  {1,7,9,13},
  {1,7,9,13,15},
  {1,7,9,15},
  {1,7,11},
  {1,7,11,13},
  {1,7,11,13,17},
  {1,7,11,17},
  {1,7,13},
  {1,7,13,15},
  {1,7,13,17},
  {1,7,15},
  {1,7,17},
  {1,9},
  {1,9,13},
  {1,9,13,15},
  {1,9,15},
  {1,11},
  {1,11,13},
  {1,11,13,17},
  {1,11,17},
  {1,13},
  {1,13,15},
  {1,13,17},
  {1,15},
  {1,17},
  {2,4},
  {2,4,8},
  {2,4,8,10},
  {2,4,10},
  {2,4,14},
  {2,4,14,16},
  {2,4,16},
  {2,6},
  {2,6,8},
  {2,6,8,12},
  {2,6,8,12,14},
  {2,6,8,14},
  {2,6,12},
  {2,6,12,14},
  {2,6,14},
  {2,8},
  {2,8,10},
  {2,8,10,14},
  {2,8,10,14,16},
  {2,8,10,16},
  {2,8,12},
  {2,8,12,14},
  {2,8,14},
  {2,8,14,16},
  {2,8,16},
  {2,10},
  {2,10,14},
  {2,10,14,16},
  {2,10,16},
  {2,12},
  {2,12,14},
  {2,14},
  {2,14,16},
  {2,16},
  {3,5},
  {3,5,9},
  {3,5,9,11},
  {3,5,11},
  {3,5,15},
  {3,5,15,17},
  {3,5,17},
  {3,7},
  {3,7,9},
  {3,7,9,13},
  {3,7,9,13,15},
  {3,7,9,15},
  {3,7,13},
  {3,7,13,15},
  {3,7,15},
  {3,9},
  {3,9,11},
  {3,9,11,15},
  {3,9,11,15,17},
  {3,9,11,17},
  {3,9,13},
  {3,9,13,15},
  {3,9,15},
  {3,9,15,17},
  {3,9,17},
  {3,11},
  {3,11,15},
  {3,11,15,17},
  {3,11,17},
  {3,13},
  {3,13,15},
  {3,15},
  {3,15,17},
  {3,17},
  {4,6},
  {4,6,10},
  {4,6,10,12},
  {4,6,10,12,16},
  {4,6,10,16},
  {4,6,12},
  {4,6,12,16},
  {4,6,16},
  {4,8},
  {4,8,10},
  {4,8,10,14},
  {4,8,10,14,16},
  {4,8,10,16},
  {4,8,14},
  {4,8,14,16},
  {4,8,16},
  {4,10},
  {4,10,12},
  {4,10,12,16},
  {4,10,14},
  {4,10,14,16},
  {4,10,16},
  {4,12},
  {4,12,16},
  {4,14},
  {4,14,16},
  {4,16},
  {5,7},
  {5,7,11},
  {5,7,11,13},
  {5,7,11,13,17},
  {5,7,11,17},
  {5,7,13},
  {5,7,13,17},
  {5,7,17},
  {5,9},
  {5,9,11},
  {5,9,11,15},
  {5,9,11,15,17},
  {5,9,11,17},
  {5,9,15},
  {5,9,15,17},
  {5,9,17},
  {5,11},
  {5,11,13},
  {5,11,13,17},
  {5,11,15},
  {5,11,15,17},
  {5,11,17},
  {5,13},
  {5,13,17},
  {5,15},
  {5,15,17},
  {5,17},
  {6,8},
  {6,8,12},
  {6,8,12,14},
  {6,8,14},
  {6,10},
  {6,10,12},
  {6,10,12,16},
  {6,10,16},
  {6,12},
  {6,12,14},
  {6,12,16},
  {6,14},
  {6,16},
  {7,9},
  {7,9,13},
  {7,9,13,15},
  {7,9,15},
  {7,11},
  {7,11,13},
  {7,11,13,17},
  {7,11,17},
  {7,13},
  {7,13,15},
  {7,13,17},
  {7,15},
  {7,17},
  {8,10},
  {8,10,14},
  {8,10,14,16},
  {8,10,16},
  {8,12},
  {8,12,14},
  {8,14},
  {8,14,16},
  {8,16},
  {9,11},
  {9,11,15},
  {9,11,15,17},
  {9,11,17},
  {9,13},
  {9,13,15},
  {9,15},
  {9,15,17},
  {9,17},
  {10,12},
  {10,12,16},
  {10,14},
  {10,14,16},
  {10,16},
  {11,13},
  {11,13,17},
  {11,15},
  {11,15,17},
  {11,17},
  {12,14},
  {12,16},
  {13,15},
  {13,17},
  {14,16},
  {15,17}]

def dictionary (v : Fin 3) : Finset (Finset (Fin 18)) :=
  (if isRL v then listingRL else listingLR).toFinset

def visibleDictionary (v : Fin 3) :=
  (dictionary v).filter fun S => S ⊆ univ.filter (fun j : Fin 18 => j.val < 12)

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem dictionary_sizes : ∀ v, 18+(dictionary v).card=(if isRL v then 282 else 198) ∧
    12+(visibleDictionary v).card=72 := by decide +kernel

def pieces (v : Fin 3) (t : Term) (i : Fin 18) :=
  (neighbors v t i).powerset.filter (fun S => 2≤S.card)

private theorem cover0_0 : ∀ t, pieces 0 t 0 ⊆ dictionary 0 := by decide +kernel
private theorem cover0_1 : ∀ t, pieces 0 t 1 ⊆ dictionary 0 := by decide +kernel
private theorem cover0_2 : ∀ t, pieces 0 t 2 ⊆ dictionary 0 := by decide +kernel
private theorem cover0_3 : ∀ t, pieces 0 t 3 ⊆ dictionary 0 := by decide +kernel
private theorem cover0_4 : ∀ t, pieces 0 t 4 ⊆ dictionary 0 := by decide +kernel
private theorem cover0_5 : ∀ t, pieces 0 t 5 ⊆ dictionary 0 := by decide +kernel
private theorem cover0_6 : ∀ t, pieces 0 t 6 ⊆ dictionary 0 := by decide +kernel
private theorem cover0_7 : ∀ t, pieces 0 t 7 ⊆ dictionary 0 := by decide +kernel
private theorem cover0_8 : ∀ t, pieces 0 t 8 ⊆ dictionary 0 := by decide +kernel
private theorem cover0_9 : ∀ t, pieces 0 t 9 ⊆ dictionary 0 := by decide +kernel
private theorem cover0_10 : ∀ t, pieces 0 t 10 ⊆ dictionary 0 := by decide +kernel
private theorem cover0_11 : ∀ t, pieces 0 t 11 ⊆ dictionary 0 := by decide +kernel
private theorem cover0_12 : ∀ t, pieces 0 t 12 ⊆ dictionary 0 := by decide +kernel
private theorem cover0_13 : ∀ t, pieces 0 t 13 ⊆ dictionary 0 := by decide +kernel
private theorem cover0_14 : ∀ t, pieces 0 t 14 ⊆ dictionary 0 := by decide +kernel
private theorem cover0_15 : ∀ t, pieces 0 t 15 ⊆ dictionary 0 := by decide +kernel
private theorem cover0_16 : ∀ t, pieces 0 t 16 ⊆ dictionary 0 := by decide +kernel
private theorem cover0_17 : ∀ t, pieces 0 t 17 ⊆ dictionary 0 := by decide +kernel
private theorem cover1_0 : ∀ t, pieces 1 t 0 ⊆ dictionary 1 := by decide +kernel
private theorem cover1_1 : ∀ t, pieces 1 t 1 ⊆ dictionary 1 := by decide +kernel
private theorem cover1_2 : ∀ t, pieces 1 t 2 ⊆ dictionary 1 := by decide +kernel
private theorem cover1_3 : ∀ t, pieces 1 t 3 ⊆ dictionary 1 := by decide +kernel
private theorem cover1_4 : ∀ t, pieces 1 t 4 ⊆ dictionary 1 := by decide +kernel
private theorem cover1_5 : ∀ t, pieces 1 t 5 ⊆ dictionary 1 := by decide +kernel
private theorem cover1_6 : ∀ t, pieces 1 t 6 ⊆ dictionary 1 := by decide +kernel
private theorem cover1_7 : ∀ t, pieces 1 t 7 ⊆ dictionary 1 := by decide +kernel
private theorem cover1_8 : ∀ t, pieces 1 t 8 ⊆ dictionary 1 := by decide +kernel
private theorem cover1_9 : ∀ t, pieces 1 t 9 ⊆ dictionary 1 := by decide +kernel
private theorem cover1_10 : ∀ t, pieces 1 t 10 ⊆ dictionary 1 := by decide +kernel
private theorem cover1_11 : ∀ t, pieces 1 t 11 ⊆ dictionary 1 := by decide +kernel
private theorem cover1_12 : ∀ t, pieces 1 t 12 ⊆ dictionary 1 := by decide +kernel
private theorem cover1_13 : ∀ t, pieces 1 t 13 ⊆ dictionary 1 := by decide +kernel
private theorem cover1_14 : ∀ t, pieces 1 t 14 ⊆ dictionary 1 := by decide +kernel
private theorem cover1_15 : ∀ t, pieces 1 t 15 ⊆ dictionary 1 := by decide +kernel
private theorem cover1_16 : ∀ t, pieces 1 t 16 ⊆ dictionary 1 := by decide +kernel
private theorem cover1_17 : ∀ t, pieces 1 t 17 ⊆ dictionary 1 := by decide +kernel
private theorem cover2_0 : ∀ t, pieces 2 t 0 ⊆ dictionary 2 := by decide +kernel
private theorem cover2_1 : ∀ t, pieces 2 t 1 ⊆ dictionary 2 := by decide +kernel
private theorem cover2_2 : ∀ t, pieces 2 t 2 ⊆ dictionary 2 := by decide +kernel
private theorem cover2_3 : ∀ t, pieces 2 t 3 ⊆ dictionary 2 := by decide +kernel
private theorem cover2_4 : ∀ t, pieces 2 t 4 ⊆ dictionary 2 := by decide +kernel
private theorem cover2_5 : ∀ t, pieces 2 t 5 ⊆ dictionary 2 := by decide +kernel
private theorem cover2_6 : ∀ t, pieces 2 t 6 ⊆ dictionary 2 := by decide +kernel
private theorem cover2_7 : ∀ t, pieces 2 t 7 ⊆ dictionary 2 := by decide +kernel
private theorem cover2_8 : ∀ t, pieces 2 t 8 ⊆ dictionary 2 := by decide +kernel
private theorem cover2_9 : ∀ t, pieces 2 t 9 ⊆ dictionary 2 := by decide +kernel
private theorem cover2_10 : ∀ t, pieces 2 t 10 ⊆ dictionary 2 := by decide +kernel
private theorem cover2_11 : ∀ t, pieces 2 t 11 ⊆ dictionary 2 := by decide +kernel
private theorem cover2_12 : ∀ t, pieces 2 t 12 ⊆ dictionary 2 := by decide +kernel
private theorem cover2_13 : ∀ t, pieces 2 t 13 ⊆ dictionary 2 := by decide +kernel
private theorem cover2_14 : ∀ t, pieces 2 t 14 ⊆ dictionary 2 := by decide +kernel
private theorem cover2_15 : ∀ t, pieces 2 t 15 ⊆ dictionary 2 := by decide +kernel
private theorem cover2_16 : ∀ t, pieces 2 t 16 ⊆ dictionary 2 := by decide +kernel
private theorem cover2_17 : ∀ t, pieces 2 t 17 ⊆ dictionary 2 := by decide +kernel

theorem covers (v : Fin 3) (t : Term) (i : Fin 18) : pieces v t i ⊆ dictionary v := by
  fin_cases v <;> fin_cases i
  · exact cover0_0 t
  · exact cover0_1 t
  · exact cover0_2 t
  · exact cover0_3 t
  · exact cover0_4 t
  · exact cover0_5 t
  · exact cover0_6 t
  · exact cover0_7 t
  · exact cover0_8 t
  · exact cover0_9 t
  · exact cover0_10 t
  · exact cover0_11 t
  · exact cover0_12 t
  · exact cover0_13 t
  · exact cover0_14 t
  · exact cover0_15 t
  · exact cover0_16 t
  · exact cover0_17 t
  · exact cover1_0 t
  · exact cover1_1 t
  · exact cover1_2 t
  · exact cover1_3 t
  · exact cover1_4 t
  · exact cover1_5 t
  · exact cover1_6 t
  · exact cover1_7 t
  · exact cover1_8 t
  · exact cover1_9 t
  · exact cover1_10 t
  · exact cover1_11 t
  · exact cover1_12 t
  · exact cover1_13 t
  · exact cover1_14 t
  · exact cover1_15 t
  · exact cover1_16 t
  · exact cover1_17 t
  · exact cover2_0 t
  · exact cover2_1 t
  · exact cover2_2 t
  · exact cover2_3 t
  · exact cover2_4 t
  · exact cover2_5 t
  · exact cover2_6 t
  · exact cover2_7 t
  · exact cover2_8 t
  · exact cover2_9 t
  · exact cover2_10 t
  · exact cover2_11 t
  · exact cover2_12 t
  · exact cover2_13 t
  · exact cover2_14 t
  · exact cover2_15 t
  · exact cover2_16 t
  · exact cover2_17 t

/-- All other higher-star columns of the full physical coefficient matrix vanish. -/
theorem leaf_eq_zero_of_outside (v : Fin 3) (sk : Bool) (i : Fin 18) (S : Finset (Fin 18))
    (hs : 2 ≤ S.card) (hout : S ∉ dictionary v) : leaf (data v false) sk i S=0 := by
  rw [←cached_eq]
  unfold leaf
  apply sum_eq_zero
  intro t _
  have ns : ¬ S ⊆ neighbors v t i := by
    intro h
    apply hout
    apply covers v t i
    change S ∈ (neighbors v t i).powerset.filter (fun R => 2≤R.card)
    exact mem_filter.mpr ⟨mem_powerset.mpr h,hs⟩
  obtain ⟨j,hj,hn⟩ := Finset.not_subset.mp ns
  have zero : integerVec v false t i j=0 := by simpa [neighbors] using hn
  have zv : (cached v false).vec t i j=0 := by
    obtain ⟨a,b⟩ := t
    cases b <;> simp_all [Data.vec,cached,integerVec,PSD.entry]
  apply mul_eq_zero_of_right
  exact Finset.prod_eq_zero hj zv

end Sarkozy.RecordInduction.UpperRepair.DenseMerge
