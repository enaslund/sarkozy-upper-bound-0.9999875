module

public import Supplement.PhysicalUpperMergeGeometry
public import Supplement.PhysicalUpperSoftNineSelected

/-! Fixed charges for the 60 degree-three merge patterns, with both signs
summed independently on each of the 310 selected bands. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair
open Sarkozy.PartV Sarkozy.UpperComparison Sarkozy.HsumProof Sarkozy.RecordInduction.UpperRepair Finset

def mergeState : PType × PType → Bool
  | (.D,.R) | (.R,.D) | (.S,.R) | (.R,.S) => true
  | _ => false

def lineState : PType × PType → Bool
  | (.L,.R) | (.R,.L) | (.L,.C) | (.C,.L) => true
  | _ => false

def mergeCharge (t : PType × PType) : pattern t → ℚ :=
  match t with
  | (.D,.R) => fun φ => if φ.1=0 then 10 else 4
  | (.R,.D) => fun φ => if φ.1.2=2 then 12 else 2
  | (.S,.R) | (.R,.S) => fun _ => 3
  | _ => fun _ => 0

def changedCharge (j : UpIdx) := mergeCharge j.2.1 j.2.2

def mergeSum : PType × PType → ℚ
  | (.D,.R) => 108
  | (.R,.D) => 96
  | (.S,.R) | (.R,.S) => 36
  | _ => 0

theorem charge_nonneg : ∀ j,0 ≤ changedCharge j := by decide +kernel

theorem merge_sums : ∀ t, (∑ j ∈ changedOf t,changedCharge j)=mergeSum t := by decide +kernel

theorem published_merge_prices : ∀ b : Fin 310,∀ t,mergeState t=true →
    mergeSum t ≤ (UpperPrice.stateCap b t).1 ∧ mergeSum t ≤ (UpperPrice.stateCap b t).2 := by
  decide +kernel

theorem other_states : ∀ t, OutsideNine t → mergeState t=false → lineState t=false →
    changedOf t=∅ ∧ stateIdx t=none := by
  unfold OutsideNine
  decide +kernel

theorem active_counts :
    (univ.filter fun j : UpIdx => upperFate j=.changed ∧ mergeState j.2.1=true).card=60 ∧
    (univ.filter fun j : UpIdx => upperFate j=.changed ∧ lineState j.2.1=true).card=12 := by decide +kernel

theorem empty_caps {t} (h : stateIdx t=none) (b : Fin 310) :
    0≤(UpperPrice.stateCap b t).1 ∧ 0≤(UpperPrice.stateCap b t).2 := by
  obtain ⟨x,y⟩ := t
  cases x <;> cases y <;> first | contradiction | exact ⟨ledS_nonneg ..,ledA_nonneg ..⟩

end Sarkozy.RecordInduction.Selected.Repair
