module

public import Supplement.SelectedReservedLowSchur

/-! A physical degree-two arm has at most two possible singleton centre cells.
The finite check uses the signed six-site edge arrays of the actual law. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate.Low
open Finset Matrix Sarkozy.FiveType Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.JointRows.PaleyGauss
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime]

def side : Arms→Bool := Sum.elim (fun _=>false) (fun _=>true)
def sites (d : Bool) (s : Finset I) : Finset I :=
  univ.filter fun i=>armGraph d (.inl i) s≠0 ∨ armGraph d (.inr i) s≠0

set_option maxHeartbeats 0 in
theorem sites_le : ∀ (d : Bool) (s : Finset I), 2 ≤ s.card → (sites d s).card ≤ 2 := by decide +kernel

set_option maxHeartbeats 0 in
theorem sites_high : ∀ (d : Bool) (s : Finset I), 3 < s.card → sites d s=∅ := by decide +kernel

noncomputable def region (ν : I→FiniteLaw (ZMod p)) (d : Bool) (s : Finset I) : Finset (ZMod p) := by
  classical
  exact (sites d s).biUnion fun j=>univ.filter fun t=>(ν j).weight t≠0

theorem mem_region (ν : I→FiniteLaw (ZMod p)) (d : Bool) (s : Finset I) (t : ZMod p) :
    t∈region ν d s ↔ ∃i∈sites d s,(ν i).weight t≠0 := by
  classical
  simp [region]

theorem region_subset (ν : I→FiniteLaw (ZMod p)) (d : Bool) (s : Finset I) :
    region ν d s ⊆ cellUnion ν := by
  intro t h;obtain ⟨i,_,hi⟩ := (mem_region ..).mp h
  exact mem_filter.mpr ⟨mem_univ _,i,hi⟩

def center (i : Fin 12) : I := Sum.elim id id (index.symm i)

theorem coefficient_site {i : Fin 12} {c : Arms} (nz : A i c≠0) : center i∈sites (side c) (armSet c) := by
  have aux (z : I⊕I) (s : J) (d : Bool) (h : armGraph d z s≠0) : Sum.elim id id z∈sites d s := by
    cases z with
    | inl a => exact mem_filter.mpr ⟨mem_univ _,Or.inl h⟩
    | inr a => exact mem_filter.mpr ⟨mem_univ _,Or.inr h⟩
  cases c with
  | inl s => exact aux (index.symm i) s false fun e=>nz (by rw [A,←(arm_real _ _).1,e];norm_num)
  | inr s => exact aux (index.symm i) s true fun e=>nz (by rw [A,←(arm_real _ _).2,e];norm_num)

open Classical in
noncomputable def masked (ν : I→FiniteLaw (ZMod p)) (f g : (I→ZMod p)→ℝ) (t : ZMod p) (c : Arms) : ℝ :=
  if t∈region ν (side c) (armSet c) then armTest ν f g t c else 0

theorem paired (ν : I→FiniteLaw (ZMod p)) (f g : (I→ZMod p)→ℝ) (t : ZMod p) :
    armPair (observed ν f g t) (masked ν f g t)=armPair (observed ν f g t) (armTest ν f g t) := by
  classical
  apply sum_congr rfl
  intro c _
  by_cases ht : t∈region ν (side c) (armSet c)
  · rw [masked,ite_eq_left ht]
  · have zero (i : Fin 12) : A i c*observed ν f g t i=0 := by
      by_cases z : A i c=0
      · rw [z,zero_mul]
      · have no : (ν (center i)).weight t=0 := by
          by_contra non;exact ht ((mem_region ..).mpr ⟨center i,coefficient_site z,non⟩)
        have obs : observed ν f g t i=0 := by
          unfold observed sing;unfold center at no
          cases e : index.symm i with
          | inl l => rw [e] at no;exact ustar_zero _ _ _ _ _ no
          | inr l => rw [e] at no;exact ustar_zero _ _ _ _ _ no
        rw [obs,mul_zero]
    rw [show (∑i,A i c*observed ν f g t i)=0 by simp only [zero,sum_const_zero],zero_mul,zero_mul]

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate.Low
