module

public import Supplement.SelectedUpperRootHistoricalHighRemaining

/-! A compositional result for streaming historical class replays. A block's
public statement retains its two boundary keys, mass and 24 anchor tables.
The tokens witnessing those simultaneous statements can remain private. -/
@[expose] public section
namespace Sarkozy.HistoricalHigh

open F3Kernel HistoricalAssembly HistoricalFull HistoricalForest Labellings SpectralD
open Supplement.AnchorPrice HistoricalFull.FourColumns

abbrev HighTable := Fin 5 → Fin 3 → Bool → ℕ

def highTable (rows : List (List ℕ)) : HighTable :=
  fun j i b => (rows.getD j []).getD (2*i.val+b.toNat) 0

def highBases (c : Cut) : List Basis := List.ofFn (fun j : Fin 5 => (row c j).basis)

theorem high_at {c : Cut} {eval : Basis → List ℕ} {rows : List (List ℕ)}
    (h : (highBases c).map eval=rows) (j : Fin 5) (i : Fin 3) (b : Bool) :
    (eval (row c j).basis).getD (2*i.val+b.toNat) 0 = highTable rows j i b := by
  unfold highTable
  rw [←h]
  have hj : j.val < ((highBases c).map eval).length := by simp [highBases]
  rw [List.getD_eq_getElem _ _ hj,List.getElem_map]
  simp only [highBases,List.getElem_ofFn]

def Span (c : Cut) (lo hi mass : ℕ) (low : Table) (high : HighTable) : Prop :=
  ∃ cs, Verified c lo hi mass cs low ∧ ∀ j i b, charge c j i b (chunksOutputs (constants c) lo cs)=high j i b

theorem Span.of_block {c : Cut} (block : Block c) (price : Repricing block) (lo : ℕ) (hlo : lo ≤ block.first) :
    Span c lo block.last block.mass block.prices price.amount :=
  ⟨block.chunks,block.verified lo hlo,price.correct lo hlo⟩

private theorem output_append {c : Cut} (lo : ℕ) (xs ys : List CertificateChunk) :
    chunksOutputs (constants c) lo (xs++ys)=
      chunksOutputs (constants c) lo xs++chunksOutputs (constants c) (chunksLast lo xs) ys := by
  induction xs generalizing lo with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append,chunksOutputs,chunksLast,ih,List.append_assoc]

theorem Span.join {c : Cut} {lo mid hi m n : ℕ} {u v : Table} {a b : HighTable}
    (hx : Span c lo mid m u a) (hy : Span c mid hi n v b) :
    Span c lo hi (m+n) (add u v) (fun j i p => a j i p+b j i p) := by
  obtain ⟨xs,x,px⟩ := hx
  obtain ⟨ys,y,py⟩ := hy
  refine ⟨xs++ys,x.append y,?_⟩
  intro j i p
  change charge c j i p _=a j i p+b j i p
  rw [output_append,x.last,←px j i p,←py j i p]
  simp only [charge,weightSum,List.map_append,List.sum_append]

theorem Span.high_operator {c : Cut} {mid : ℕ} {low : Table} {high : HighTable}
    (span : Span c 0 mid (remainingMass c) low high) (ordered : mid ≤ startKey)
    (j : Fin 5) (paid : ∀ i b, high j i b ≤ remaining c j i b)
    {p : ℕ} [Fact p.Prime] (w : WeilBound (ZMod p)) (h4 : Extraction.FourCycleBound p)
    (hp : anchor j ≤ p) (hne : (injLabellings (ZMod p) (physical c).G).Nonempty) :
    let D := physical c
    let B := polynomial c j (Real.sqrt p)⁻¹
    ‖LinearMap.toContinuousLinearMap (Cx.nsOp D hne)‖ ≤ B ∧
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC (D.halfLaw hne).weight
      (Cx.nsKer (p := p) D))‖ ≤ B := by
  obtain ⟨_,v,hv⟩ := span
  exact operator_of_remaining c j v ordered (fun i b => (hv j i b).trans_le (paid i b)) w h4 hp hne

end Sarkozy.HistoricalHigh
