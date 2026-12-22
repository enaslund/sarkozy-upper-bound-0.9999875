module

public import Supplement.SelectedUpperRootHistoricalHighLeaves

/-! Physical LL20 and LL22 nonstar norms at the five high anchors. Both operators
use the original signs and the injective half-law. Their remaining finite inputs
specify an exhaustive checked tree and six integer totals on that same tree. -/
@[expose] public section
namespace Sarkozy.HistoricalHigh

open Finset Extraction ExtractionK F3Kernel Labellings UpperCapsPaper SpectralD
open Supplement.AnchorPrice HistoricalForest

noncomputable def physical : Cut → Cuts.SpecData Slot
  | .ll20 => Root.LL20 | .ll22 => Root.LL22

private noncomputable def code (c : Cut) : Fin 36 ≃ (physical c).cut.Half := match c with
  | .ll20 => GraphData.equiv20 | .ll22 => GraphData.equiv22

noncomputable def polynomial (c : Cut) (j : Fin 5) (r : ℝ) : ℝ :=
  ∑ k ∈ ({2,3,4} : Finset ℕ), (upper c j k:ℝ)*r^k

private theorem graph_price (c : Cut) (j : Fin 5) (k : ℕ) :
    HistoricalSums.coefficient (n8 c) (n10 c) (entry c j k) =
      parityPrice (entry c j k) * grRowsR c.graph (grGraded (anchor j)) 36 univ ^ 2 /
        (1-gpEhat c.graph (anchor j) 36)^k := by
  cases c
  · exact historical_price_graph20 _ (anchor_pos j)
  · exact historical_price_graph22 _ (anchor_pos j)

theorem operator (c : Cut) (j : Fin 5) {cs : List CertificateChunk} {last : ℕ}
    (h : ChunksAccepted (constants c) last cs) (full : FullCoverage c cs)
    (totals : Within c j (chunksOutputs (constants c) last cs)) {p : ℕ} [Fact p.Prime]
    (w : WeilBound (ZMod p)) (h4 : FourCycleBound p) (hp : anchor j ≤ p)
    (hne : (injLabellings (ZMod p) (physical c).G).Nonempty) :
    let D := physical c
    let B := polynomial c j (Real.sqrt p)⁻¹
    ‖LinearMap.toContinuousLinearMap (Cx.nsOp D hne)‖ ≤ B ∧
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC (D.halfLaw hne).weight
      (Cx.nsKer (p := p) D))‖ ≤ B := by
  classical
  intro D B
  let G := constants c
  have ht : G.WellFormedT := by cases c; exacts [LL20_wellFormedT,LL22_wellFormedT]
  have hc : G.Coherent := by cases c; exacts [LL20_coherent,LL22_coherent]
  have htab : ValidComponentTables G := by cases c; exacts [LL20_validComponentTables,LL22_validComponentTables]
  let os := chunksOutputs G last cs
  let P := outputsFamily os
  let records := outputRecordFunction G os
  obtain ⟨hpart,hvalid,hsize⟩ := checked_partition_data ht hc htab h (family_of_coverage c h full)
  let r := (Real.sqrt (p:ℝ))⁻¹
  let cost z := gpLeafCoef c.graph c.sign (anchor j) 36 (decT G.ET) z (records z)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hcoef (k : ℕ) (hk : k ∈ ({2,3,4} : Finset ℕ)) :
      ∑ z ∈ P.filter (fun z => (records z).k=k), cost z ≤ upper c j k := by
    have hz : k=2 ∨ k=3 ∨ k=4 := by simpa using hk
    let i : Fin 3 := ⟨k-2,by omega⟩
    have hi : i.val+2=k := by dsimp [i]; omega
    have hu := upper_sound c j i
    have hs := checked_parity c j h i totals
    dsimp only at hs
    rw [hi] at hu hs
    apply le_trans _ hu
    rw [graph_price]
    unfold cost
    rw [sum_gpLeafCoef]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs (sq_nonneg _))
      (pow_nonneg (sub_nonneg.mpr (ehat c j).le) _)
  have hs : P.image (fun z => (records z).k) ⊆ ({2,3,4} : Finset ℕ) := by
    rintro k hk
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
    exact hsize z hz
  have hprice : (∑ k ∈ P.image (fun z => (records z).k),
      (∑ z ∈ P.filter (fun z => (records z).k=k), cost z)*r^k) ≤ B := by
    apply (sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hcoef k (hs hk)) (pow_nonneg hr _)).trans
    apply sum_le_sum_of_subset_of_nonneg hs
    intro k _ _
    positivity
  have hB : 0 ≤ B := by
    apply sum_nonneg
    intro k _
    positivity
  have hhalf := D.half_nonempty hne
  have hcoord : (injLabellings (ZMod p) c.graph).Nonempty := by
    cases c
    · exact GraphData.pullbackGraph_nonempty _ GraphData.equiv20 hhalf
    · exact GraphData.pullbackGraph_nonempty _ GraphData.equiv22 hhalf
  have he (u v) : (u,v) ∈ c.graph.E ↔ (code c u,code c v) ∈ D.halfGraph.E := by
    cases c <;> exact GraphData.mem_pullbackGraph _ _ _ _
  have hsign (u v) : D.sgn (code c u) (code c v) = c.sign u v := by cases c <;> rfl
  have hvs (u v) : c.sign u v=0 ∨ c.sign u v=1 ∨ c.sign u v= -1 := by
    cases c; exacts [GraphData.sign20_values u v,GraphData.sign22_values u v]
  have hant (u v) : c.sign v u = -c.sign u v := by
    cases c; exacts [GraphData.sign20_antisymm u v,GraphData.sign22_antisymm u v]
  have hedge (e) (he : e ∈ decT G.ET) : c.sign e.1 e.2 ≠ 0 := by
    cases c; exacts [GraphData.sign20_cross he,GraphData.sign22_cross he]
  have hmap : (decT G.ET).map ((code c).prodCongr (code c)).toEmbedding=D.crossPairs := by
    cases c; exacts [GraphData.cross20_map,GraphData.cross22_map]
  have hp2 : p≠2 := by have := (coordinates c j).2.1; omega
  have hR : ∀ v, ‖Cx.nsOp D hne v‖ ≤ B*‖v‖ := by
    apply Cx.kernelOp_norm_le_of_bilinear _ _ hB
    intro f g
    have hb := nonstar_bound_equiv c.graph D.halfGraph (code c) he hcoord hhalf
      (decT G.ET) c.sign D.sgn hsign (fun u v =>
        (gp_extraction_leaf_partition_grouped w hp2 h4 c.graph c.sign hvs hant hcoord
          (by decide : Fintype.card (Fin 36) ≤ 36) (decT G.ET) hedge P hpart records hvalid
          (anchor_pos j) (by exact_mod_cast hp) (ehat c j) u v).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprice (Real.sqrt_nonneg _))
            (Real.sqrt_nonneg _))) f g
    rw [hmap] at hb
    simp only [Cx.nsKer_eq,Cuts.SpecData.halfLaw]
    exact hb
  exact ⟨ContinuousLinearMap.opNorm_le_bound _ hB hR,ContinuousLinearMap.opNorm_le_bound _ hB
    (kernelOpC_norm_le_of_real _ _ hB hR)⟩

end Sarkozy.HistoricalHigh
