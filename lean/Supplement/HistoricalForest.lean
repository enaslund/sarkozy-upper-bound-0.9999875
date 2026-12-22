module

public import Supplement.LowBandGeometry

/-! # From historical certificate tokens to the low-anchor operators

A chain of accepted chunks defines the mathematical class and extraction record of each
leaf. Its common root family specifies which edge sets are covered. For the historical
prices each anchor has two integer sums per witness size, with the odd sum multiplied by
`√2`. Theorems below keep those sums indexed by the very same checked outputs.
-/

@[expose] public section

namespace Sarkozy.HistoricalForest

open Finset Extraction ExtractionK F3Kernel Labellings UpperCapsPaper

/-- A successfully replayed leaf supplies its physical extraction record, independently
of the numerical factors used by the scalar accumulator of the packed checker. -/
theorem chunkOutput_valid {G : Consts} (hT : G.WellFormedT) (hcoh : G.Coherent)
    (htables : ValidComponentTables G) {last : ℕ} {toks : List ℕ} {summary : Summary}
    (h : chunk G last toks = some summary) {o : LeafOutput}
    (ho : o ∈ leafOutputs G toks (startState last)) :
    (o.mathRecord G).Valid (decT G.ET) o.datum := by
  have hc : o.cylinder ∈ trace G toks (startState last) := by
    rw [← leafOutputs_cylinders]
    exact List.mem_map_of_mem ho
  have hl := leafOutputs_sound ho
  let t := o.checkedTrace G hl
  obtain ⟨st, hr, _, _⟩ := chunk_run h
  have hv := (run_valid hT hcoh toks (startState last) st hr
    (by simp [pend, startState])).2 o.cylinder hc
  have hclass := classDatum_M_of_T hcoh hv.1 hv.2
  have hvalid := t.record_valid hclass
    (htables o.k t.pattern t.admissible t.pattern_lt t.pattern_diagZero)
  rw [hcoh, hv.1.1, hv.1.2] at hvalid
  rw [LeafOutput.mathRecord_eq hl]
  exact hvalid

theorem chunksOutput_valid {G : Consts} (hT : G.WellFormedT) (hcoh : G.Coherent)
    (htables : ValidComponentTables G) {cs : List CertificateChunk} {last : ℕ}
    (h : ChunksAccepted G last cs) {o : LeafOutput} (ho : o ∈ chunksOutputs G last cs) :
    (o.mathRecord G).Valid (decT G.ET) o.datum := by
  induction cs generalizing last with
  | nil => cases ho
  | cons c cs ih =>
    rcases List.mem_append.mp ho with ho | ho
    · exact chunkOutput_valid hT hcoh htables h.1 ho
    · exact ih h.2 ho

/-- Integer weights in one witness-size bin; computed directly on the replay outputs. -/
noncomputable def weightSum (os : List LeafOutput) (k : ℕ) (w : LeafOutput → ℕ) : ℕ :=
  (os.map fun o => if o.k = k then w o else 0).sum

noncomputable def outputPrice (G : Consts) (H : OrientedGraph (Fin 36))
    (sgn : Fin 36 → Fin 36 → ℤ) (j : Fin 19) (o : LeafOutput) : ℝ :=
  historicalLeafPrice H sgn (ll20Row j).1 (decT G.ET) o.datum (o.mathRecord G)

/-- A scalar value in the historical fixed-point format for a leaf with `k` witnesses. -/
noncomputable def dyadicPrice (k even odd : ℕ) : ℝ :=
  ((even : ℝ) + Real.sqrt 2 * (odd : ℝ)) / 2^(96*(36-k))

private theorem dyadicPrice_add (k e o e' o' : ℕ) :
    dyadicPrice k e o + dyadicPrice k e' o' = dyadicPrice k (e+e') (o+o') := by
  unfold dyadicPrice
  push_cast
  ring

/-- Integer domination of both parity sums gives a bound on the sum of the true
prices for every output of the indicated witness size. -/
theorem outputPriceSum_le {os : List LeafOutput} (k : ℕ) (f : LeafOutput → ℝ)
    (even odd : LeafOutput → ℕ)
    (hf : ∀ o ∈ os, o.k = k → f o ≤ dyadicPrice k (even o) (odd o)) :
    (os.map fun o => if o.k = k then f o else 0).sum ≤
      dyadicPrice k (weightSum os k even) (weightSum os k odd) := by
  induction os with
  | nil => simp [dyadicPrice, weightSum]
  | cons a os ih =>
    have ht := ih (fun o ho => hf o (List.mem_cons_of_mem _ ho))
    by_cases ha : a.k = k
    · have := add_le_add (hf a List.mem_cons_self ha) ht
      rw [dyadicPrice_add] at this
      simpa [weightSum, ha] using this
    · simpa [weightSum, ha] using ht

/-- The products assigned to the checked outputs and the two finite integer
comparisons at each of the 57 anchor/size pairs in one cut. -/
structure PriceReplay (G : Consts) (H : OrientedGraph (Fin 36))
    (sgn : Fin 36 → Fin 36 → ℤ) (entry : Fin 19 → ℕ → HistoricalSums.Entry)
    (os : List LeafOutput) where
  even : Fin 19 → LeafOutput → ℕ
  odd : Fin 19 → LeafOutput → ℕ
  leaf : ∀ j o, o ∈ os → outputPrice G H sgn j o ≤ dyadicPrice o.k (even j o) (odd j o)
  even_sum : ∀ j k, k ∈ ({2,3,4} : Finset ℕ) → weightSum os k (even j) ≤ (entry j k).evenSum
  odd_sum : ∀ j k, k ∈ ({2,3,4} : Finset ℕ) → weightSum os k (odd j) ≤ (entry j k).oddSum

theorem PriceReplay.sum_le {G : Consts} {H : OrientedGraph (Fin 36)}
    {sgn : Fin 36 → Fin 36 → ℤ} {entry : Fin 19 → ℕ → HistoricalSums.Entry}
    {os : List LeafOutput} (R : PriceReplay G H sgn entry os) (j : Fin 19)
    (k : ℕ) (hk : k ∈ ({2,3,4} : Finset ℕ)) (hsize : (entry j k).size = k) :
    (os.map fun o => if o.k = k then outputPrice G H sgn j o else 0).sum ≤ parityPrice (entry j k) := by
  refine (outputPriceSum_le k _ _ _ (fun o ho he => (R.leaf j o ho).trans_eq (by rw [he]))).trans ?_
  unfold dyadicPrice parityPrice
  rw [hsize]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact add_le_add (by exact_mod_cast R.even_sum j k hk)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast R.odd_sum j k hk) (Real.sqrt_nonneg _))

/-- Regroup the analytical prices of the disjoint classes back into the original
binary-tree trace. Injectivity of the cylinder key follows from accepted disjointness. -/
theorem checked_class_price_sum {G : Consts} (hT : G.WellFormedT) {cs : List CertificateChunk}
    {last : ℕ} (h : ChunksAccepted G last cs) (H : OrientedGraph (Fin 36))
    (sgn : Fin 36 → Fin 36 → ℤ) (j : Fin 19) (k : ℕ) :
    let os := chunksOutputs G last cs
    let records := outputRecordFunction G os
    ∑ c ∈ (outputsFamily os).filter (fun c => (records c).k = k),
      historicalLeafPrice H sgn (ll20Row j).1 (decT G.ET) c (records c) =
      (os.map fun o => if o.k = k then outputPrice G H sgn j o else 0).sum := by
  intro os records
  have hn := chunksOutputs_nodup hT h
  rw [Finset.sum_filter, sum_outputsFamily hn]
  apply congrArg List.sum
  apply List.map_congr_left
  intro o ho
  have hl := chunksOutputs_sound ho
  simp only [records, os, outputRecordFunction_apply hn ho, LeafOutput.mathRecord_size hl, outputPrice]

/-- The accepted trace gives the entire finite analytic input, once its roots cover
the nonstars and its own parity sums satisfy the archived caps. -/
theorem checked_partition_data {G : Consts} (hT : G.WellFormedT) (hcoh : G.Coherent)
    (htables : ValidComponentTables G) {cs : List CertificateChunk} {last : ℕ}
    (h : ChunksAccepted G last cs) (hroots : chunksFamily G cs = nonstars (decT G.ET)) :
    let os := chunksOutputs G last cs
    let records := outputRecordFunction G os
    IsExactPartition (decT G.ET) (outputsFamily os) (nonstars (decT G.ET)) ∧
    (∀ c ∈ outputsFamily os, (records c).Valid (decT G.ET) c) ∧
    (∀ c ∈ outputsFamily os, (records c).k ∈ ({2,3,4} : Finset ℕ)) := by
  intro os records
  have hn := chunksOutputs_nodup hT h
  refine ⟨?_, ?_, ?_⟩
  · unfold os outputsFamily
    rw [chunksOutputs_data, ← hroots]
    exact (chunks_tiling hT h).isExactPartition
  · exact fun _ hd => outputRecords_valid hn _ (fun _ ho => chunksOutput_valid hT hcoh htables h ho) hd
  · intro c hd
    simpa only [mem_insert, mem_singleton] using
      (outputRecords_size hn (fun _ ho => chunksOutputs_sound ho) hd)

/-- The checked historical forest implies all nineteen LL20 form bounds on the physical half law. -/
theorem LL20_nonstarAnchorTables {cs : List CertificateChunk} {last : ℕ}
    (h : ChunksAccepted LL20 last cs) (hroots : chunksFamily LL20 cs = nonstars (decT LL20.ET))
    (R : PriceReplay LL20 GraphData.graph20 GraphData.sign20 historicalEntry20 (chunksOutputs LL20 last cs)) :
    NonstarAnchorTables := by
  obtain ⟨hpart, hv, hs⟩ := checked_partition_data LL20_wellFormedT LL20_coherent LL20_validComponentTables h hroots
  apply nonstarAnchorTables_of_partition _ hpart _ hv hs
  intro j k hk
  rw [checked_class_price_sum LL20_wellFormedT h]
  apply R.sum_le j k hk
  have hcoord (t : Fin 3) := (ll20_historical_rounded j t).2.1
  simp only [mem_insert, mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact hcoord 0
  · exact hcoord 1
  · exact hcoord 2

/-- Instantiate the LL22 physical operator theorem with the records of the replayed forest. -/
noncomputable def LL22_partition {cs : List CertificateChunk} {last : ℕ}
    (h : ChunksAccepted LL22 last cs) (hroots : chunksFamily LL22 cs = nonstars (decT LL22.ET))
    (R : PriceReplay LL22 GraphData.graph22 GraphData.sign22 historicalEntry22 (chunksOutputs LL22 last cs)) :
    HistoricalPartition22 := by
  obtain ⟨hpart, hv, hs⟩ := checked_partition_data LL22_wellFormedT LL22_coherent LL22_validComponentTables h hroots
  refine ⟨_,hpart,_,hv,hs,?_⟩
  intro j k hk
  rw [checked_class_price_sum LL22_wellFormedT h]
  apply R.sum_le j k hk
  have hcoord (t : Fin 3) := (ll22_historical_coordinates j t).2
  simp only [mem_insert, mem_singleton] at hk
  rcases hk with rfl | rfl | rfl
  · exact hcoord 0
  · exact hcoord 1
  · exact hcoord 2

open SpectralD in
/-- Both real and complex norms on the LL20 half law at each historical anchor. -/
theorem LL20_operator_bounds {cs : List CertificateChunk} {last : ℕ}
    (h : ChunksAccepted LL20 last cs) (hroots : chunksFamily LL20 cs = nonstars (decT LL20.ET))
    (R : PriceReplay LL20 GraphData.graph20 GraphData.sign20 historicalEntry20 (chunksOutputs LL20 last cs))
    (j : Fin 19) {p : ℕ} [Fact p.Prime] (hW : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hp : ((ll20Row j).1 : ℝ) ≤ p) :
    let hne := Root.LL20_low_nonempty (low_of_historical_anchor j hp) hW
    let r := (Real.sqrt (p : ℝ))⁻¹
    let row := ll20Row j
    let B := (row.2.1 : ℝ) * r^2 + (row.2.2.1 : ℝ) * r^3 + (row.2.2.2 : ℝ) * r^4
    ‖LinearMap.toContinuousLinearMap (Cx.nsOp Root.LL20 hne)‖ ≤ B ∧
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC (Root.LL20.halfLaw hne).weight
      (Cx.nsKer (p := p) Root.LL20))‖ ≤ B := by
  intro hne r row B
  have hlow := low_of_historical_anchor j hp
  obtain ⟨_, _, h₂, h₃, h₄, _⟩ := ll20Anchors_sorted j
  have hB : 0 ≤ B := by dsimp [B, row, r]; positivity
  have hR : ∀ v, ‖Cx.nsOp Root.LL20 hne v‖ ≤ B * ‖v‖ := by
    apply Cx.kernelOp_norm_le_of_bilinear _ _ hB
    intro f g
    simpa only [Cx.nsKer_eq] using
      LL20_nonstarAnchorTables h hroots R j p hW (by omega) h4 hp hne f g
  exact ⟨ContinuousLinearMap.opNorm_le_bound _ hB hR, ContinuousLinearMap.opNorm_le_bound _ hB
    (kernelOpC_norm_le_of_real _ _ hB hR)⟩

open SpectralD in
/-- Both real and complex norms on the LL22 half law at each historical anchor. -/
theorem LL22_operator_bounds {cs : List CertificateChunk} {last : ℕ}
    (h : ChunksAccepted LL22 last cs) (hroots : chunksFamily LL22 cs = nonstars (decT LL22.ET))
    (R : PriceReplay LL22 GraphData.graph22 GraphData.sign22 historicalEntry22 (chunksOutputs LL22 last cs))
    (j : Fin 19) {p : ℕ} [Fact p.Prime] (hW : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hp : ((ll20Row j).1 : ℝ) ≤ p) :
    let hne := Root.LL22_low_nonempty (low_of_historical_anchor j hp) hW
    let B := historicalPolynomial22 j (Real.sqrt p)⁻¹
    ‖LinearMap.toContinuousLinearMap (Cx.nsOp Root.LL22 hne)‖ ≤ B ∧
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC (Root.LL22.halfLaw hne).weight
      (Cx.nsKer (p := p) Root.LL22))‖ ≤ B :=
  (LL22_partition h hroots R).operator_bounds_at_anchor j hW h4 hp

end Sarkozy.HistoricalForest
