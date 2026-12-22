module
public import Supplement.PhysicalUpperLineDenseLRNeighbors

/-! The concrete Schur row and column budgets on the 180 listed LR supports. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.LR
open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralD.StarMatrix
open Sarkozy.Extraction Sarkozy.ExtractionK
def singles (i j : I) : ℕ := if (i,j)∈base ∨ (j,i)∈base then 1 else 0
def leaves (i : I) (S : Finset I) : ℕ := if S⊆rowAdj i ∨ S⊆colAdj i then 1 else 0

theorem leaves_eq (i : I) (S : Finset I) : leaves i S=(if S⊆intH base i ∨ S⊆coverRowH base i then 1 else 0) := by
  rw [leaves,rowAdj_ok,colAdj_ok]

def envelope : Key→Key→ℕ
  | .inl i,.inl j=>singles i j
  | .inl i,.inr S=>leaves i S.1
  | .inr S,.inl j=>leaves j S.1
  | .inr _,.inr _=>0

def weight : Key→ℕ := Sum.elim (fun _=>4) (fun _=>1)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private def singleCost (i : I) : ℕ := (∑ j,singles i j*4)+(listingLR.map (leaves i)).sum

private theorem s0 : singleCost 0≤48 := by decide +kernel
private theorem s1 : singleCost 1≤48 := by decide +kernel
private theorem s2 : singleCost 2≤48 := by decide +kernel
private theorem s3 : singleCost 3≤48 := by decide +kernel
private theorem s4 : singleCost 4≤48 := by decide +kernel
private theorem s5 : singleCost 5≤48 := by decide +kernel
private theorem s6 : singleCost 6≤48 := by decide +kernel
private theorem s7 : singleCost 7≤48 := by decide +kernel
private theorem s8 : singleCost 8≤48 := by decide +kernel
private theorem s9 : singleCost 9≤48 := by decide +kernel
private theorem s10 : singleCost 10≤48 := by decide +kernel
private theorem s11 : singleCost 11≤48 := by decide +kernel
private theorem s12 : singleCost 12≤48 := by decide +kernel
private theorem s13 : singleCost 13≤48 := by decide +kernel
private theorem s14 : singleCost 14≤48 := by decide +kernel
private theorem s15 : singleCost 15≤48 := by decide +kernel
private theorem s16 : singleCost 16≤48 := by decide +kernel
private theorem s17 : singleCost 17≤48 := by decide +kernel

private theorem list_sum {J : Type*} [DecidableEq J] (f : J→ℕ) (l : List J) :
    ∑ j∈l.toFinset,f j≤(l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases mem : a∈l.toFinset
    · simpa only [List.toFinset_cons,insert_eq_of_mem mem,List.map_cons,List.sum_cons] using
        (ih.trans (Nat.le_add_left (l.map f).sum (f a)))
    · simpa only [List.toFinset_cons,sum_insert mem,List.map_cons,List.sum_cons] using Nat.add_le_add_left ih (f a)

theorem single_gate (i : I) : (∑ j,singles i j*4)+(∑ S∈dictionary 0,leaves i S)≤48 := by
  have hl : ∑ S∈dictionary 0,leaves i S≤(listingLR.map (leaves i)).sum := list_sum (leaves i) listingLR
  refine (Nat.add_le_add_left hl _).trans ?_
  change singleCost i≤48
  fin_cases i
  · exact s0
  · exact s1
  · exact s2
  · exact s3
  · exact s4
  · exact s5
  · exact s6
  · exact s7
  · exact s8
  · exact s9
  · exact s10
  · exact s11
  · exact s12
  · exact s13
  · exact s14
  · exact s15
  · exact s16
  · exact s17

private def testLeaf (S : Finset I) : Bool := decide ((∑ i,leaves i S*4)≤12)

private def chunk0 := (listingLR.drop 0).take 15
private theorem chunk0_ok : chunk0.all testLeaf=true := by decide +kernel
private def chunk1 := (listingLR.drop 15).take 15
private theorem chunk1_ok : chunk1.all testLeaf=true := by decide +kernel
private def chunk2 := (listingLR.drop 30).take 15
private theorem chunk2_ok : chunk2.all testLeaf=true := by decide +kernel
private def chunk3 := (listingLR.drop 45).take 15
private theorem chunk3_ok : chunk3.all testLeaf=true := by decide +kernel
private def chunk4 := (listingLR.drop 60).take 15
private theorem chunk4_ok : chunk4.all testLeaf=true := by decide +kernel
private def chunk5 := (listingLR.drop 75).take 15
private theorem chunk5_ok : chunk5.all testLeaf=true := by decide +kernel
private def chunk6 := (listingLR.drop 90).take 15
private theorem chunk6_ok : chunk6.all testLeaf=true := by decide +kernel
private def chunk7 := (listingLR.drop 105).take 15
private theorem chunk7_ok : chunk7.all testLeaf=true := by decide +kernel
private def chunk8 := (listingLR.drop 120).take 15
private theorem chunk8_ok : chunk8.all testLeaf=true := by decide +kernel
private def chunk9 := (listingLR.drop 135).take 15
private theorem chunk9_ok : chunk9.all testLeaf=true := by decide +kernel
private def chunk10 := (listingLR.drop 150).take 15
private theorem chunk10_ok : chunk10.all testLeaf=true := by decide +kernel
private def chunk11 := (listingLR.drop 165).take 15
private theorem chunk11_ok : chunk11.all testLeaf=true := by decide +kernel

private theorem list_ok : listingLR.all testLeaf=true := by
  change (chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7 ++ chunk8 ++ chunk9 ++ chunk10 ++ chunk11).all testLeaf=true
  simp only [List.all_append,chunk0_ok,chunk1_ok,chunk2_ok,chunk3_ok,chunk4_ok,chunk5_ok,chunk6_ok,chunk7_ok,chunk8_ok,chunk9_ok,chunk10_ok,chunk11_ok,Bool.and_self]

theorem leaf_gate (S : Finset I) (hS : S∈dictionary 0) : ∑ i,leaves i S*4≤12 := by
  have hL : S∈listingLR := List.mem_toFinset.mp hS
  exact of_decide_eq_true (List.all_eq_true.mp list_ok S hL)

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.LR
