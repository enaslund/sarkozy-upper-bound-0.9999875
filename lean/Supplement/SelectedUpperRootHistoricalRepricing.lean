module

public import Supplement.SelectedUpperRootHistoricalHighPrefix

/-! Reprice a previously checked historical forest at any of the five high
anchors using only its finite histogram. Adjacent blocks add, with the
original state and the final root key maintained exactly. -/
@[expose] public section
namespace Sarkozy.HistoricalHigh

open F3Kernel HistoricalFull HistoricalAssembly HistoricalForest
open Supplement.AnchorPrice Supplement.PartitionData

structure Repricing {c : Cut} (b : Block c) where
  amount : Fin 5 → Fin 3 → Bool → ℕ
  correct : ∀ lo, lo ≤ b.first → ∀ j i parity,
    charge c j i parity (chunksOutputs (constants c) lo b.chunks) = amount j i parity

private theorem charged_replay (c : Cut) (tokens : List ℕ) (j : Fin 5) (i : Fin 3) (b : Bool) :
    charge c j i b (leafOutputs (constants c) tokens (startState 0)) =
      (replayWeights (constants c) (row c j).basis tokens).getD (2*i.val+b.toNat) 0 := by
  fin_cases i <;> cases b <;>
    simp [charge,even,odd,replayWeights,paritySum,replayProfiles,weightSum,Function.comp_def]

def Repricing.of_histogram {c : Cut} (block : Block c) {tokens : List ℕ} {summary : Summary}
    (one : block.chunks = [⟨tokens,summary⟩]) (head : tokens.head? = some (4*block.first))
    (eval : Basis → List ℕ)
    (checked : ∀ a, replayWeights (constants c) a tokens=eval a) : Repricing block where
  amount j i b := (eval (row c j).basis).getD (2*i.val+b.toNat) 0
  correct lo hlo j i b := by
    have htag : Nat.land (4*block.first) 3=0 := by
      change (4*block.first) &&& (2^2-1)=0
      rw [Nat.and_two_pow_sub_one_eq_mod]; omega
    have hshift : lo ≤ Nat.shiftRight (4*block.first) 2 := by
      change lo ≤ (4*block.first) >>> 2
      rw [Nat.shiftRight_eq_div_pow]; omega
    rw [one]
    simp only [chunksOutputs,List.append_nil]
    rw [(rebase (G:=constants c) head htag hshift).2,charged_replay,checked]

private theorem outputs_append' (G : Consts) (lo : ℕ) (xs ys : List CertificateChunk) :
    chunksOutputs G lo (xs++ys)=chunksOutputs G lo xs++chunksOutputs G (chunksLast lo xs) ys := by
  induction xs generalizing lo with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append,chunksOutputs,chunksLast,ih,List.append_assoc]

def Repricing.join {c : Cut} {x y : Block c} (hx : Repricing x) (hy : Repricing y)
    (ord : x.last ≤ y.first) : Repricing (x.join y ord) where
  amount j i b := hx.amount j i b + hy.amount j i b
  correct lo hlo j i b := by
    change charge c j i b (chunksOutputs _ lo (x.chunks++y.chunks))=_
    rw [outputs_append',(x.verified lo hlo).last,←hx.correct lo hlo,←hy.correct x.last ord]
    simp only [charge,weightSum,List.map_append,List.sum_append]

end Sarkozy.HistoricalHigh
