module

public import Supplement.SelectedRestorationQuartics
public import Mathlib.Data.List.Nodup

/-! Enumeration of the quartic piece multisets, keeping one representative
in nondecreasing order. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Restoration.Census

def pairs {α β : Type*} (xs : List α) (ys : α → List β) :=
  xs.flatMap fun x => (ys x).map (Prod.mk x)

private theorem pairs_nodup {α β : Type*} {xs : List α} {ys : α → List β}
    (hx : xs.Nodup) (hy : ∀ x ∈ xs, (ys x).Nodup) : (pairs xs ys).Nodup :=
  List.nodup_flatMap.mpr ⟨fun x h => (hy x h).map (fun _ _ e => congrArg Prod.snd e),
    hx.imp (fun {a b} ne z za zb => by
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp za
      obtain ⟨s,_,e⟩ := List.mem_map.mp zb
      exact ne (congrArg Prod.fst e).symm)⟩

private theorem mem_pairs {α β : Type*} (x : α) (y : β) (xs : List α) (ys : α → List β) :
    (x,y) ∈ pairs xs ys ↔ x ∈ xs ∧ y ∈ ys x := by
  simp [pairs]

def after (a : Fin 33) := (List.finRange 33).filter fun b => a ≤ b

def quarticsAt (a : Fin 33) : List Quartet :=
  (pairs (after a) fun b => pairs (after b) after).map (Prod.mk a)

def quartics : List Quartet := (List.finRange 33).flatMap quarticsAt

private theorem enumeration : quartics = pairs (List.finRange 33) (fun a =>
    pairs (after a) fun b => pairs (after b) after) := rfl

theorem quartics_nodup : quartics.Nodup := by
  rw [enumeration]
  have nd (a : Fin 33) := (List.nodup_finRange 33).filter (fun b => decide (a ≤ b))
  exact pairs_nodup (List.nodup_finRange 33) fun a _ =>
    pairs_nodup (nd a) fun b _ => pairs_nodup (nd b) fun c _ => nd c

theorem mem_quartics (a b c d : Fin 33) :
    (a,b,c,d) ∈ quartics ↔ a ≤ b ∧ b ≤ c ∧ c ≤ d := by
  simp only [enumeration,mem_pairs,after,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]

end Sarkozy.RecordInduction.Selected.Restoration.Census
