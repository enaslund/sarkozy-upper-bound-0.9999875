module

public import Supplement.SelectedUpperRootHistoricalMidpointReceipts
import all Supplement.SelectedUpperRootHistoricalHighOperators

/-! Transfer any checked price on the accepted physical leaf partition
at any real anchor to the real and complex nonstar operators. -/
@[expose] public section
namespace Sarkozy.HistoricalHigh.Midpoint

open Finset Extraction ExtractionK F3Kernel Labellings UpperCapsPaper SpectralD
open Supplement.AnchorPrice HistoricalForest

theorem operator (c : Cut) {cs : List CertificateChunk} (h : ChunksAccepted (constants c) 0 cs)
    (full : FullCoverage c cs) {Q : ℝ} (hQ : 0<Q) (hehat : gpEhat c.graph Q 36 < 1)
    (coeff : ℕ → ℝ) (hnn : ∀ k,0≤coeff k)
    (hcoef : ∀ k, k ∈ ({2,3,4}:Finset ℕ) → ck c cs k Q ≤ coeff k)
    {p : ℕ} [Fact p.Prime] (hp2 : p≠2) (w : WeilBound (ZMod p)) (h4 : FourCycleBound p) (hp : Q ≤ p)
    (hne : (injLabellings (ZMod p) (physical c).G).Nonempty) :
    let D := physical c
    let B := (∑ k ∈ ({2,3,4}:Finset ℕ),coeff k*(Real.sqrt p)⁻¹^k)/grRowsR c.graph (grGraded Q) 36 univ^2
    ‖LinearMap.toContinuousLinearMap (Cx.nsOp D hne)‖ ≤ B ∧
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC (D.halfLaw hne).weight (Cx.nsKer (p:=p) D))‖ ≤ B := by
  classical
  intro D B
  let G := constants c
  have ht : G.WellFormedT := by cases c; exacts [LL20_wellFormedT,LL22_wellFormedT]
  have hc : G.Coherent := by cases c; exacts [LL20_coherent,LL22_coherent]
  have htab : ValidComponentTables G := by cases c; exacts [LL20_validComponentTables,LL22_validComponentTables]
  let os := chunksOutputs G 0 cs
  let P := outputsFamily os
  let records := outputRecordFunction G os
  obtain ⟨hpart,hvalid,hsize⟩ := checked_partition_data ht hc htab h (family_of_coverage c h full)
  let r := (Real.sqrt (p:ℝ))⁻¹
  let cost z := gpLeafCoef c.graph c.sign Q 36 (decT G.ET) z (records z)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hs : P.image (fun z => (records z).k) ⊆ ({2,3,4} : Finset ℕ) := by
    rintro k hk
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
    exact hsize z hz
  have hprice : (∑ k ∈ P.image (fun z => (records z).k),
      (∑ z ∈ P.filter (fun z => (records z).k=k), cost z)*r^k) ≤ ∑ k ∈ ({2,3,4}:Finset ℕ), coeff k*r^k := by
    apply (sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hcoef k (hs hk)) (pow_nonneg hr _)).trans
    apply sum_le_sum_of_subset_of_nonneg hs
    intro k _ _
    exact mul_nonneg (hnn k) (pow_nonneg hr _)
  let factor := grRowsR c.graph (grGraded Q) 36 univ^2
  have hpos : 0<factor := pow_pos (zero_lt_one.trans_le (gr_rowsR_ge_one c.graph (grErr_graded hQ 36)
    (fun i => (grGraded_le_gpEhat c.graph hQ 36 i).trans_lt hehat))) _
  let sharp z := SharpHistorical.base c.graph c.sign Q 36 (decT G.ET) z (records z)
  have hsharp : (∑ k ∈ P.image (fun z => (records z).k),
      (∑ z ∈ P.filter (fun z => (records z).k=k), sharp z)*r^k) ≤ B := by
    apply (le_div_iff₀ hpos).mpr
    apply le_trans _ hprice
    rw [sum_mul]
    apply sum_le_sum
    intro k _
    rw [mul_right_comm,sum_mul]
    exact le_rfl.trans_eq (by simp only [sharp,factor,cost,SharpHistorical.base_mul])
  have hB : 0 ≤ B := div_nonneg (sum_nonneg fun k _ => mul_nonneg (hnn k) (pow_nonneg hr _)) hpos.le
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
  have hR : ∀ v, ‖Cx.nsOp D hne v‖ ≤ B*‖v‖ := by
    apply Cx.kernelOp_norm_le_of_bilinear _ _ hB
    intro f g
    have hb := nonstar_bound_equiv c.graph D.halfGraph (code c) he hcoord hhalf
      (decT G.ET) c.sign D.sgn hsign (fun u v =>
        (SharpHistorical.grouped w hp2 h4 c.graph c.sign hvs hant hcoord
          (by decide : Fintype.card (Fin 36) ≤ 36) (decT G.ET) hedge P hpart records hvalid
          hQ hp hehat u v).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsharp (Real.sqrt_nonneg _))
            (Real.sqrt_nonneg _))) f g
    rw [hmap] at hb
    simp only [Cx.nsKer_eq,Cuts.SpecData.halfLaw]
    exact hb
  exact ⟨ContinuousLinearMap.opNorm_le_bound _ hB hR,ContinuousLinearMap.opNorm_le_bound _ hB
    (kernelOpC_norm_le_of_real _ _ hB hR)⟩

end Sarkozy.HistoricalHigh.Midpoint
