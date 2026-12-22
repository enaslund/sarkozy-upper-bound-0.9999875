module

public import Supplement.SelectedUpperRootHistoricalGrid
public import Sarkozy.ExtractionK.GradedPartitionLogConvex
import all Supplement.SelectedUpperRootHistoricalHighOperators

/-! Logarithmic interpolation of the original 19 historical anchors for
the physical LL20 and LL22 nonstar operators. Both endpoints use exactly
the same exhaustive classes and ordered physical extraction records. -/
@[expose] public section
namespace Sarkozy.HistoricalHigh.LowInterpolation

open Finset Extraction ExtractionK F3Kernel Labellings UpperCapsPaper SpectralD
open Supplement.AnchorPrice HistoricalForest

noncomputable def point (j : Fin 19) : ℝ := (ll20Row j).1

def cap (c : Cut) (j : Fin 19) (k : ℕ) : ℚ :=
  let e := HistoricalForest.entry c j k
  (e.numerator:ℚ)/e.denominator

noncomputable def price (c : Cut) (a b : Fin 19) (Q : ℝ) (k : ℕ) : ℝ :=
  let t := Real.log (Q/point a)/Real.log (point b/point a)
  gpM c.graph 36 Q * ((cap c a k:ℝ)/gpM c.graph 36 (point a))^(1-t) *
    ((cap c b k:ℝ)/gpM c.graph 36 (point b))^t

private theorem point_pos (j : Fin 19) : 0 < point j := by
  have h := (ll20Anchors_sorted j).1
  unfold point
  exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℚ)<2^47) h)

private theorem price_nonneg (c : Cut) (a b : Fin 19) (Q : ℝ) (k : ℕ) : 0 ≤ price c a b Q k := by
  have hm (x : ℝ) : 0 ≤ gpM c.graph 36 x := by
    unfold gpM
    rw [Fintype.card_fin]
    positivity
  have hc (j) : 0 ≤ (cap c j k:ℝ) := by unfold cap; push_cast; positivity
  unfold price
  exact mul_nonneg (mul_nonneg (hm _) (Real.rpow_nonneg (div_nonneg (hc _) (hm _)) _))
    (Real.rpow_nonneg (div_nonneg (hc _) (hm _)) _)

private def book : Cut → List HistoricalSums.Entry | .ll20 => HistoricalSums.ll20 | .ll22 => HistoricalSums.ll22

set_option maxRecDepth 20000 in
private theorem entry_checks (c : Cut) : ∀ j : Fin 19, ∀ i : Fin 3,
    let e := HistoricalForest.entry c j (i.val+2)
    (e.anchor:ℚ)=(ll20Row j).1 ∧ e.size=i.val+2 ∧ e ∈ book c := by
  cases c <;> decide +kernel

private theorem paid_anchor (c : Cut) {cs : List CertificateChunk} {last : ℕ}
    (h : ChunksAccepted (constants c) last cs)
    (totals : TotalsWithin c (chunksOutputs (constants c) last cs))
    (j : Fin 19) (k : ℕ) (hk : k ∈ ({2,3,4}:Finset ℕ)) :
    let os := chunksOutputs (constants c) last cs
    gpLeafCk c.graph c.sign 36 (decT (constants c).ET) (outputsFamily os)
        (outputRecordFunction (constants c) os) k (point j) ≤ cap c j k := by
  intro os
  let e := HistoricalForest.entry c j k
  have ht : (constants c).WellFormedT := by cases c; exacts [LL20_wellFormedT,LL22_wellFormedT]
  have hks : k=2 ∨ k=3 ∨ k=4 := by simpa using hk
  let i : Fin 3 := ⟨k-2,by omega⟩
  have hi : i.val+2=k := by dsimp [i]; omega
  have hz := entry_checks c j i
  dsimp only at hz
  rw [hi] at hz
  have he : (e.anchor:ℝ) = point j := by simpa only [point,Rat.cast_natCast] using congrArg (fun q : ℚ => (q:ℝ)) hz.1
  have hepos := he.trans_gt (point_pos j)
  have hc : HistoricalSums.coefficient (n8 c) (n10 c) e ≤ cap c j k := by
    unfold cap
    push_cast
    cases c
    · exact HistoricalSums.ll20_coefficient_le e hz.2.2
    · exact HistoricalSums.ll22_coefficient_le e hz.2.2
  have hbook : HistoricalSums.coefficient (n8 c) (n10 c) e =
      parityPrice e * grRowsR c.graph (grGraded e.anchor) 36 univ ^ 2 /
        (1-gpEhat c.graph e.anchor 36)^e.size := by
    cases c
    · exact historical_price_graph20 e hepos
    · exact historical_price_graph22 e hepos
  apply le_trans _ hc
  rw [hbook,he,hz.2.1]
  unfold gpLeafCk
  rw [sum_gpLeafCoef]
  apply div_le_div_of_nonneg_right _ (pow_nonneg (sub_nonneg.mpr (anchor_ehat c j).le) k)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold point
  rw [checked_class_price_sum ht h]
  exact (priceReplay c h totals).sum_le j k hk hz.2.1

noncomputable def envelope (c : Cut) (a b : Fin 19) (Q r : ℝ) : ℝ :=
  ∑ k ∈ ({2,3,4}:Finset ℕ), price c a b Q k*r^k

/-- The interpolated physical operator, including both the real and complex norms,
at every prime beyond the point where the cap is evaluated. -/
theorem operator (c : Cut) {cs : List CertificateChunk} {last : ℕ}
    (h : ChunksAccepted (constants c) last cs) (full : FullCoverage c cs)
    (totals : TotalsWithin c (chunksOutputs (constants c) last cs)) (a b : Fin 19) {Q : ℝ}
    (hab : point a < point b) (hlo : point a ≤ Q) (hhi : Q ≤ point b)
    {p : ℕ} [Fact p.Prime] (w : WeilBound (ZMod p)) (h4 : FourCycleBound p) (hp : Q ≤ p)
    (hne : (injLabellings (ZMod p) (physical c).G).Nonempty) :
    let D := physical c
    let B := envelope c a b Q (Real.sqrt p)⁻¹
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
      (∑ z ∈ P.filter (fun z => (records z).k=k), cost z)*r^k) ≤ B := by
    apply (sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hcoef k (hs hk)) (pow_nonneg hr _)).trans
    apply sum_le_sum_of_subset_of_nonneg hs
    intro k _ _
    exact mul_nonneg (price_nonneg c a b Q k) (pow_nonneg hr _)
  have hB : 0 ≤ B := by
    apply sum_nonneg
    intro k _
    exact mul_nonneg (price_nonneg c a b Q k) (pow_nonneg hr _)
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
        (gp_extraction_leaf_partition_grouped w hp2 h4 c.graph c.sign hvs hant hcoord
          (by decide : Fintype.card (Fin 36) ≤ 36) (decT G.ET) hedge P hpart records hvalid
          hQ hp hehat u v).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprice (Real.sqrt_nonneg _))
            (Real.sqrt_nonneg _))) f g
    rw [hmap] at hb
    simp only [Cx.nsKer_eq,Cuts.SpecData.halfLaw]
    exact hb
  exact ⟨ContinuousLinearMap.opNorm_le_bound _ hB hR,ContinuousLinearMap.opNorm_le_bound _ hB
    (kernelOpC_norm_le_of_real _ _ hB hR)⟩

/-- Only the same two remaining finite spans that already price the high grid are needed. -/
theorem of_gap {c : Cut} {mid : ℕ} {low : HistoricalAssembly.Table} {high : HighTable}
    (span : Span c (headEnd c) mid (gapMass c) low high) (ordered : mid ≤ HistoricalFull.FourColumns.startKey)
    (paid : ∀ j i b,low j i b ≤ lowRoom c j i b) (a b : Fin 19) {Q : ℝ}
    (hab : point a < point b) (hlo : point a ≤ Q) (hhi : Q ≤ point b)
    {p : ℕ} [Fact p.Prime] (w : WeilBound (ZMod p)) (h4 : FourCycleBound p) (hp : Q ≤ p)
    (hne : (injLabellings (ZMod p) (physical c).G).Nonempty) :
    let D := physical c
    let B := envelope c a b Q (Real.sqrt p)⁻¹
    ‖LinearMap.toContinuousLinearMap (Cx.nsOp D hne)‖ ≤ B ∧
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC (D.halfLaw hne).weight (Cx.nsKer (p := p) D))‖ ≤ B := by
  obtain ⟨_,h,full,totals⟩ := low_of_gap span ordered paid
  exact operator c h full totals a b hab hlo hhi w h4 hp hne

end Sarkozy.HistoricalHigh.LowInterpolation
