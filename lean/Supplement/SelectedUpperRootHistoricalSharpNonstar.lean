module

public import Supplement.SelectedUpperRootHistoricalSharpExtraction
public import Supplement.SelectedUpperRootHistoricalBandNonstar
import all Supplement.SelectedUpperRootHistoricalInterpolation
import all Supplement.SelectedUpperRootHistoricalBandData
import all Supplement.SelectedUpperRootHistoricalHighOperators

/-! Divide the interpolated historical receipts by the full-row factor at
the exact band start. This division uses the sharpened physical estimate at
the prime and monotonicity of the factor-free leaf coefficient. -/
@[expose] public section
namespace Sarkozy.HistoricalHigh.LowInterpolation.Sharp

open Finset Extraction ExtractionK F3Kernel Labellings UpperCapsPaper SpectralD
open Supplement.AnchorPrice HistoricalForest Band

theorem operator (c : Cut) {cs : List CertificateChunk} {last : ℕ}
    (h : ChunksAccepted (constants c) last cs) (full : FullCoverage c cs)
    (totals : TotalsWithin c (chunksOutputs (constants c) last cs)) (a b : Fin 19) {Q : ℝ}
    (hab : point a < point b) (hlo : point a ≤ Q) (hhi : Q ≤ point b)
    {p : ℕ} [Fact p.Prime] (w : WeilBound (ZMod p)) (h4 : FourCycleBound p) (hp : Q ≤ p)
    (hne : (injLabellings (ZMod p) (physical c).G).Nonempty) :
    let D := physical c
    let B := envelope c a b Q (Real.sqrt p)⁻¹ / grRowsR c.graph (grGraded Q) 36 univ^2
    ‖LinearMap.toContinuousLinearMap (Cx.nsOp D hne)‖ ≤ B ∧
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC (D.halfLaw hne).weight (Cx.nsKer (p := p) D))‖ ≤ B := by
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
  let cost z := gpLeafCoef c.graph c.sign Q 36 (decT G.ET) z (records z)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hQ := lt_of_lt_of_le (point_pos a) hlo
  have hehat := (gpEhat_anti c.graph 36 (point_pos a) hlo).trans_lt (anchor_ehat c a)
  have hcoef (k : ℕ) (hk : k ∈ ({2,3,4} : Finset ℕ)) :
      ∑ z ∈ P.filter (fun z => (records z).k=k), cost z ≤ price c a b Q k :=
    (gp_logconvex_coefficients_leaf c.graph c.sign 36 (decT G.ET) P records hvalid k
      (point_pos a) hab hlo hhi rfl (anchor_ehat c a)
      (paid_anchor c h totals a k hk) (paid_anchor c h totals b k hk)).1
  have hs : P.image (fun z => (records z).k) ⊆ ({2,3,4} : Finset ℕ) := by
    rintro k hk
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
    exact hsize z hz
  have hprice : (∑ k ∈ P.image (fun z => (records z).k),
      (∑ z ∈ P.filter (fun z => (records z).k=k), cost z)*r^k) ≤ envelope c a b Q r := by
    apply (sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hcoef k (hs hk)) (pow_nonneg hr _)).trans
    apply sum_le_sum_of_subset_of_nonneg hs
    intro k _ _
    exact mul_nonneg (price_nonneg c a b Q k) (pow_nonneg hr _)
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
  have hB : 0 ≤ B := div_nonneg (sum_nonneg fun k _ => mul_nonneg (price_nonneg c a b Q k) (pow_nonneg hr _)) hpos.le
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
  have hp2 : p≠2 := by
    have hl : (2:ℝ)^47 ≤ point a := by unfold point; exact_mod_cast (ll20Anchors_sorted a).1
    have hpmin := hl.trans (hlo.trans hp)
    rintro rfl
    norm_num at hpmin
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

theorem band_norm {c : Cut} {mid : ℕ} {low : HistoricalAssembly.Table} {high : HighTable}
    (span : Span c (headEnd c) mid (gapMass c) low high) (ordered : mid ≤ HistoricalFull.FourColumns.startKey)
    (paid : ∀ j i b,low j i b ≤ lowRoom c j i b) (b : Fin 301)
    {p : ℕ} [Fact p.Prime] (hw : WeilBound (ZMod p)) (hf : FourCycleBound p) (hp : start b ≤ p)
    (hne : (injLabellings (ZMod p) (physical c).G).Nonempty) :
    let D := physical c
    let B := Band.poly c b (Real.sqrt p)⁻¹/grRowsR c.graph (grGraded (start b)) 36 univ^2
    ‖LinearMap.toContinuousLinearMap (Cx.nsOp D hne)‖ ≤ B ∧
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC (D.halfLaw hne).weight (Cx.nsKer (p:=p) D))‖ ≤ B := by
  obtain ⟨hxy,hx,hy,_⟩ := band_located b
  have hab : point (left b) < point (right b) := by rw [point_eq,point_eq]; exact_mod_cast hxy
  have hlo : point (left b) ≤ start b := by rw [point_eq]; exact_mod_cast hx
  have hhi : (start b:ℝ) ≤ point (right b) := by rw [point_eq]; exact_mod_cast hy
  obtain ⟨_,hs,full,totals⟩ := low_of_gap span ordered paid
  have h := operator c hs full totals (left b) (right b) hab hlo hhi hw hf (by exact_mod_cast hp) hne
  have he := envelope_le c b (show 0≤(Real.sqrt p)⁻¹ by positivity)
  have hdiv := div_le_div_of_nonneg_right he (sq_nonneg (grRowsR c.graph (grGraded (start b)) 36 univ))
  exact ⟨h.1.trans hdiv,h.2.trans hdiv⟩

end Sarkozy.HistoricalHigh.LowInterpolation.Sharp
