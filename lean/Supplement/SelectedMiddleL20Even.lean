module

public import Supplement.SelectedMiddleL20Counts
public import Sarkozy.Variance.RootMarginal

/-! The admissible even pair is an ordered pair of distinct choices from the
signed neighbourhood of the four old core labels after the two old pair
labels are excluded. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Completions.Even
open Finset Sarkozy.Variance.RootMarginal Sarkozy.L20Cap
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

def pool (C : CoreT K) := signedNbhd (C.val 0) (C.val 1) (C.val 2) (C.val 3)
def old (b : PairT K) : Finset K := {b.val.1,b.val.2}
def choices (x : CoreT K×PairT K) := pool x.1 \ old x.2

theorem mem_pool {C : CoreT K} {v : K} : v∈pool C ↔ Accepts v C.val := by
  rw [pool,signedNbhd,mem_filter]
  simp only [mem_univ,true_and,Accepts,chi]
  norm_cast

theorem mem_choices (x : CoreT K×PairT K) (e : PairT K) :
    e∈even x ↔ e.val∈(choices x).offDiag := by
  classical
  have h := e.property
  simp only [even,mem_filter,mem_univ,true_and,good,choices,mem_offDiag,mem_sdiff,mem_pool,
    old,mem_insert,mem_singleton,Fin.forall_fin_two,ends,Matrix.cons_val_zero,Matrix.cons_val_one]
  grind

theorem cardinal (x : CoreT K×PairT K) : (even x).card=(choices x).offDiag.card := by
  classical
  refine card_bij' (fun e _ => e.val) (fun a ha => ⟨a,(mem_offDiag.mp ha).2.2⟩) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · intro e he; exact (mem_choices x e).1 he
  · intro a ha
    exact (mem_choices x ⟨a,(mem_offDiag.mp ha).2.2⟩).2 ha

theorem deleted_two (x : CoreT K×PairT K) : ((old x.2)∩pool x.1).card≤2 :=
  (card_le_card inter_subset_left).trans card_le_two

theorem count_real (x : CoreT K×PairT K) : ((choices x).card:ℝ)=(pool x.1).card-
    ((old x.2∩pool x.1).card:ℝ) := by
  rw [choices,card_sdiff, Nat.cast_sub (card_le_card inter_subset_right)]

end Sarkozy.RecordInduction.MiddleRoot.L20.Completions.Even
