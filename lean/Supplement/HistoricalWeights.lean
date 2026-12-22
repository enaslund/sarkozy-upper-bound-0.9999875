module

public import Supplement.HistoricalPartial
public import Supplement.AnchorPrice
public import Supplement.PartitionDataProfile

/-! # Physical operator bounds from checked tokens and integer totals

Each parity contribution uses the witness exponent and every ordered insertion degree
decoded from that leaf. The finite hypotheses for the full operator are acceptance,
root coverage and integer inequalities for exactly those contributions.
-/

@[expose] public section

namespace Sarkozy.HistoricalForest

open Finset Extraction ExtractionK F3Kernel Labellings UpperCapsPaper
open Supplement.AnchorPrice Supplement.PartitionData

def constants : Cut → Consts
  | .ll20 => LL20 | .ll22 => LL22

def entry : Cut → Fin 19 → ℕ → HistoricalSums.Entry
  | .ll20 => historicalEntry20 | .ll22 => historicalEntry22

noncomputable def evenAt (c : Cut) (j : Fin 19) (o : LeafOutput) : ℕ :=
  evenWeight (basisAt c j).base (profile (constants c) o)

noncomputable def oddAt (c : Cut) (j : Fin 19) (o : LeafOutput) : ℕ :=
  oddWeight (basisAt c j).base (profile (constants c) o)

private theorem anchor_real (c : Cut) (j : Fin 19) :
    ((basisAt c j).anchor : ℝ) = (ll20Row j).1 := by
  simpa only [Rat.cast_natCast] using congrArg (fun x : ℚ => (x : ℝ)) (basisAt_anchor c j)

theorem anchor_ehat (c : Cut) (j : Fin 19) : gpEhat c.graph (ll20Row j).1 36 < 1 := by
  rw [← anchor_real c j]
  exact member_ehat c (basisAt_mem c j)

private theorem chunk_facts {G : Consts} (hM : MatrixWord G.EM) (hT : G.WellFormedT)
    (hcoh : G.Coherent) {cs : List CertificateChunk} {last : ℕ} (h : ChunksAccepted G last cs)
    {o : LeafOutput} (ho : o ∈ chunksOutputs G last cs) :
    o.cylinder.Coherent ∧ IsClassDatum (decM G.EM) (decM o.cylinder.pm, decM o.cylinder.am) ∧
      FreeDegreeCounts G o.cylinder := by
  induction cs generalizing last with
  | nil => cases ho
  | cons c cs ih =>
    rcases List.mem_append.mp ho with ho | ho
    · have hc : o.cylinder ∈ trace G c.tokens (startState last) := by
        rw [← leafOutputs_cylinders]
        exact List.mem_map_of_mem ho
      obtain ⟨st, hr, _, _⟩ := chunk_run h.1
      have hv := (run_valid hT hcoh c.tokens (startState last) st hr
        (by simp [pend, startState])).2 _ hc
      exact ⟨hv.1, classDatum_M_of_T hcoh hv.1 hv.2, chunk_freeDegreeCounts hM hT hcoh h.1 _ hc⟩
    · exact ih h.2 ho

/-- Every accepted leaf has its fixed-point even or odd historical weight at all 19 anchors. -/
theorem checked_leaf_price (c : Cut) {cs : List CertificateChunk} {last : ℕ}
    (h : ChunksAccepted (constants c) last cs) (j : Fin 19) {o : LeafOutput}
    (ho : o ∈ chunksOutputs (constants c) last cs) :
    outputPrice (constants c) c.graph c.sign j o ≤ dyadicPrice o.k (evenAt c j o) (oddAt c j o) := by
  let G := constants c
  have hM : MatrixWord G.EM := by cases c; exacts [LL20_matrixWordM, LL22_matrixWordM]
  have hT : G.WellFormedT := by cases c; exacts [LL20_wellFormedT, LL22_wellFormedT]
  have hcoh : G.Coherent := by cases c; exacts [LL20_coherent, LL22_coherent]
  have htab : ValidComponentTables G := by cases c; exacts [LL20_validComponentTables, LL22_validComponentTables]
  have hadj : AdjacencyCounts G (graphAdj c.graph) := by
    cases c; exacts [GraphData.graph20_adjacencyCounts, GraphData.graph22_adjacencyCounts]
  have hd : G.d ≤ 20 := by cases c <;> decide
  obtain ⟨hC,hdata,hf⟩ := chunk_facts hM hT hcoh h ho
  let a := basisAt c j
  have ha := basisAt_mem c j
  have hpos : 0 < (a.anchor : ℝ) := by exact_mod_cast member_anchor_pos c ha
  have hb := historical_price_le (chunksOutputs_sound ho) c.graph c.sign hadj hf hdata htab hpos
    (member_ehat c ha) a.base
    (fun s hs => member_sqrt c ha false s (hs.trans hd))
    (fun s hs => member_sqrt c ha true s (hs.trans hd))
  rw [hcoh, hC.1, hC.2, anchor_real c j] at hb
  exact hb

/-- The only pricing comparisons left for a complete forest are sums of natural numbers. -/
def TotalsWithin (c : Cut) (os : List LeafOutput) : Prop :=
  ∀ (j : Fin 19) (k : ℕ), k ∈ ({2,3,4} : Finset ℕ) →
    weightSum os k (evenAt c j) ≤ (entry c j k).evenSum ∧
    weightSum os k (oddAt c j) ≤ (entry c j k).oddSum

noncomputable def priceReplay (c : Cut) {cs : List CertificateChunk} {last : ℕ}
    (h : ChunksAccepted (constants c) last cs) (totals : TotalsWithin c (chunksOutputs (constants c) last cs)) :
    PriceReplay (constants c) c.graph c.sign (entry c) (chunksOutputs (constants c) last cs) where
  even := evenAt c
  odd := oddAt c
  leaf j _ ho := checked_leaf_price c h j ho
  even_sum j k hk := (totals j k hk).1
  odd_sum j k hk := (totals j k hk).2


open SpectralD in
/-- Norms of the physical LL20 kernel restricted to the checked root family. -/
theorem LL20_partial_weights {cs : List CertificateChunk} {last : ℕ}
    (h : ChunksAccepted LL20 last cs) (j : Fin 19) {p : ℕ} [Fact p.Prime]
    (hW : WeilBound (ZMod p)) (h4 : FourCycleBound p) (hp : ((ll20Row j).1 : ℝ) ≤ p) :
    let hne := Root.LL20_low_nonempty (low_of_historical_anchor j hp) hW
    let μ := Root.LL20.halfLaw hne
    let K := partialKernel (p := p) LL20 cs GraphData.equiv20 GraphData.sign20
    let B := partialPolynomial GraphData.graph20 (ll20Row j).1 (Real.sqrt p)⁻¹
      (chunksOutputs LL20 last cs) (evenAt .ll20 j) (oddAt .ll20 j)
    ‖LinearMap.toContinuousLinearMap (Spectral.kernelOp μ K)‖ ≤ B ∧
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC μ.weight K)‖ ≤ B := by
  intro hne μ K B
  have hh := Root.LL20.half_nonempty hne
  exact partial_operator_bounds LL20_wellFormedT LL20_coherent LL20_validComponentTables h
    GraphData.graph20 GraphData.sign20 GraphData.sign20_values GraphData.sign20_antisymm
    (fun _ he => GraphData.sign20_cross he) Root.LL20.halfGraph GraphData.equiv20
    (GraphData.mem_pullbackGraph _ _) j hW h4 hp (anchor_ehat .ll20 j)
    (GraphData.pullbackGraph_nonempty _ GraphData.equiv20 hh) hh _ _
    (fun _ ho => checked_leaf_price .ll20 h j ho)

open SpectralD in
/-- Norms of the physical LL22 kernel restricted to the checked root family. -/
theorem LL22_partial_weights {cs : List CertificateChunk} {last : ℕ}
    (h : ChunksAccepted LL22 last cs) (j : Fin 19) {p : ℕ} [Fact p.Prime]
    (hW : WeilBound (ZMod p)) (h4 : FourCycleBound p) (hp : ((ll20Row j).1 : ℝ) ≤ p) :
    let hne := Root.LL22_low_nonempty (low_of_historical_anchor j hp) hW
    let μ := Root.LL22.halfLaw hne
    let K := partialKernel (p := p) LL22 cs GraphData.equiv22 GraphData.sign22
    let B := partialPolynomial GraphData.graph22 (ll20Row j).1 (Real.sqrt p)⁻¹
      (chunksOutputs LL22 last cs) (evenAt .ll22 j) (oddAt .ll22 j)
    ‖LinearMap.toContinuousLinearMap (Spectral.kernelOp μ K)‖ ≤ B ∧
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC μ.weight K)‖ ≤ B := by
  intro hne μ K B
  have hh := Root.LL22.half_nonempty hne
  exact partial_operator_bounds LL22_wellFormedT LL22_coherent LL22_validComponentTables h
    GraphData.graph22 GraphData.sign22 GraphData.sign22_values GraphData.sign22_antisymm
    (fun _ he => GraphData.sign22_cross he) Root.LL22.halfGraph GraphData.equiv22
    (GraphData.mem_pullbackGraph _ _) j hW h4 hp (anchor_ehat .ll22 j)
    (GraphData.pullbackGraph_nonempty _ GraphData.equiv22 hh) hh _ _
    (fun _ ho => checked_leaf_price .ll22 h j ho)

end Sarkozy.HistoricalForest
