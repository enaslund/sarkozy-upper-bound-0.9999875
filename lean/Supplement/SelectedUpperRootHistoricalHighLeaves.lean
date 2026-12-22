module

public import Supplement.SelectedUpperRootHistoricalHighBasis
public import Supplement.HistoricalFull

/-! Reprice the physical extraction records of the historical tree at the
five large-prime anchors. The natural-number obligations sum precisely the
outputs of the checked tree, with its own insertion order at every leaf. -/
@[expose] public section

namespace Sarkozy.HistoricalHigh

open Finset Extraction ExtractionK F3Kernel Labellings UpperCapsPaper
open Supplement.AnchorPrice Supplement.PartitionData HistoricalForest

noncomputable def even (c : Cut) (j : Fin 5) (o : LeafOutput) : ℕ :=
  evenWeight (row c j).basis.base (profile (constants c) o)

noncomputable def odd (c : Cut) (j : Fin 5) (o : LeafOutput) : ℕ :=
  oddWeight (row c j).basis.base (profile (constants c) o)

noncomputable def leafPrice (c : Cut) (j : Fin 5) (o : LeafOutput) : ℝ :=
  historicalLeafPrice c.graph c.sign (anchor j) (decT (constants c).ET) o.datum (o.mathRecord (constants c))

private theorem checked_facts {G : Consts} (hm : MatrixWord G.EM) (ht : G.WellFormedT)
    (hc : G.Coherent) {cs : List CertificateChunk} {last : ℕ} (h : ChunksAccepted G last cs)
    {o : LeafOutput} (ho : o ∈ chunksOutputs G last cs) :
    o.cylinder.Coherent ∧ IsClassDatum (decM G.EM) (decM o.cylinder.pm, decM o.cylinder.am) ∧
      FreeDegreeCounts G o.cylinder := by
  induction cs generalizing last with
  | nil => cases ho
  | cons c cs ih =>
    rcases List.mem_append.mp ho with ho | ho
    · have hmem : o.cylinder ∈ trace G c.tokens (startState last) := by
        rw [← leafOutputs_cylinders]
        exact List.mem_map_of_mem ho
      obtain ⟨st, hr, _, _⟩ := chunk_run h.1
      have hv := (run_valid ht hc c.tokens (startState last) st hr
        (by simp [pend,startState])).2 _ hmem
      exact ⟨hv.1,classDatum_M_of_T hc hv.1 hv.2,chunk_freeDegreeCounts hm ht hc h.1 _ hmem⟩
    · exact ih h.2 ho

theorem checked_leaf (c : Cut) (j : Fin 5) {cs : List CertificateChunk} {last : ℕ}
    (h : ChunksAccepted (constants c) last cs) {o : LeafOutput}
    (ho : o ∈ chunksOutputs (constants c) last cs) :
    leafPrice c j o ≤ dyadicPrice o.k (even c j o) (odd c j o) := by
  let G := constants c
  have hM : MatrixWord G.EM := by cases c; exacts [LL20_matrixWordM,LL22_matrixWordM]
  have hT : G.WellFormedT := by cases c; exacts [LL20_wellFormedT,LL22_wellFormedT]
  have hcoh : G.Coherent := by cases c; exacts [LL20_coherent,LL22_coherent]
  have htab : ValidComponentTables G := by cases c; exacts [LL20_validComponentTables,LL22_validComponentTables]
  have hadj : AdjacencyCounts G (graphAdj c.graph) := by
    cases c; exacts [GraphData.graph20_adjacencyCounts, GraphData.graph22_adjacencyCounts]
  have hd : G.d ≤ 20 := by cases c <;> decide
  obtain ⟨hC,hdata,hf⟩ := checked_facts hM hT hcoh h ho
  have hb := historical_price_le (chunksOutputs_sound ho) c.graph c.sign hadj hf hdata htab (anchor_pos j)
    (ehat c j) (row c j).basis.base
    (fun s hs => factor_sqrt c j false s (hs.trans hd))
    (fun s hs => factor_sqrt c j true s (hs.trans hd))
  rw [hcoh,hC.1,hC.2] at hb
  exact hb

/-- Six exact integer sums at one high anchor, evaluated on the accepted leaf stream. -/
def Within (c : Cut) (j : Fin 5) (os : List LeafOutput) : Prop :=
  ∀ i : Fin 3, weightSum os (i.val+2) (even c j) ≤ (entry c j (i.val+2)).evenSum ∧
    weightSum os (i.val+2) (odd c j) ≤ (entry c j (i.val+2)).oddSum

theorem checked_parity (c : Cut) (j : Fin 5) {cs : List CertificateChunk} {last : ℕ}
    (h : ChunksAccepted (constants c) last cs) (i : Fin 3)
    (totals : Within c j (chunksOutputs (constants c) last cs)) :
    let G := constants c
    let os := chunksOutputs G last cs
    let records := outputRecordFunction G os
    ∑ z ∈ (outputsFamily os).filter (fun z => (records z).k=i.val+2),
      historicalLeafPrice c.graph c.sign (anchor j) (decT G.ET) z (records z) ≤ parityPrice (entry c j (i.val+2)) := by
  classical
  intro G os records
  have ht : G.WellFormedT := by cases c; exacts [LL20_wellFormedT,LL22_wellFormedT]
  have hn := chunksOutputs_nodup ht h
  rw [Finset.sum_filter, sum_outputsFamily hn]
  calc _ = (os.map fun o => if o.k=i.val+2 then leafPrice c j o else 0).sum := by
         apply congrArg List.sum
         apply List.map_congr_left
         intro o ho
         simp only [records,os,outputRecordFunction_apply hn ho,LeafOutput.mathRecord_size (chunksOutputs_sound ho),leafPrice]
         rfl
       _ ≤ _ := (outputPriceSum_le _ _ _ _ (fun o ho he => (checked_leaf c j h ho).trans_eq (by rw [he]))).trans (by
         unfold dyadicPrice parityPrice
         apply div_le_div_of_nonneg_right _ (by positivity)
         exact add_le_add (by exact_mod_cast (totals i).1)
           (mul_le_mul_of_nonneg_left (by exact_mod_cast (totals i).2) (Real.sqrt_nonneg _)))

end Sarkozy.HistoricalHigh
