module

public import Supplement.HistoricalForest

/-! # Operator bound for an individually checked part of the historical certificate

The kernel here sums only the sets in the accepted root family. Both the norm and the
dyadic sums refer to that same family, even if the supplied chain stops after one root.
-/

@[expose] public section

namespace Sarkozy.HistoricalForest

open Finset Extraction ExtractionK F3Kernel Labellings UpperCapsPaper

private theorem family_form {p : ℕ} [Fact p.Prime] (hW : WeilBound (ZMod p)) (hp2 : p ≠ 2)
    (h4 : FourCycleBound p) (H : OrientedGraph (Fin 36)) (sgn : Fin 36 → Fin 36 → ℤ)
    (hsgn : ∀ j k, sgn j k = 0 ∨ sgn j k = 1 ∨ sgn j k = -1)
    (hanti : ∀ j k, sgn k j = -sgn j k) (hne : (injLabellings (ZMod p) H).Nonempty)
    (Ex : Finset (Fin 36 × Fin 36)) (hEx : ∀ e ∈ Ex, sgn e.1 e.2 ≠ 0)
    (family : Finset (Finset (Fin 36 × Fin 36))) {classes}
    (hpart : IsExactPartition Ex classes family) {rec : Finset (Fin 36 × Fin 36) × Finset (Fin 36 × Fin 36) → LeafRecordData (Fin 36)}
    (hv : ∀ c ∈ classes, (rec c : LeafRecordData (Fin 36)).Valid Ex c)
    {q : ℝ} (hq : 0 < q) (hqp : q ≤ p) (he : gpEhat H q 36 < 1)
    (f h : (Fin 36 → ZMod p) → ℝ) :
    let μ := graphLaw H hne
    |μ.expect (fun x => f x * μ.expect (fun y =>
      (∑ S ∈ family, ∏ e ∈ S, chiPair sgn e x y) * h y))| ≤
      (∑ c ∈ classes, (Real.sqrt p)⁻¹ ^ (rec c).k * gpLeafCoef H sgn q 36 Ex c (rec c)) *
        Real.sqrt (μ.expect (fun x => f x ^ 2)) * Real.sqrt (μ.expect (fun x => h x ^ 2)) := by
  intro μ
  have hsplit (x y : Fin 36 → ZMod p) :
      ∑ S ∈ family, ∏ e ∈ S, chiPair sgn e x y =
      ∑ c ∈ classes, ∑ S ∈ cls Ex c.1 c.2, ∏ e ∈ S, chiPair sgn e x y := by
    rw [← hpart.2.2, sum_biUnion hpart.2.1]
  have hlin : μ.expect (fun x => f x * μ.expect (fun y =>
      (∑ S ∈ family, ∏ e ∈ S, chiPair sgn e x y) * h y)) =
      ∑ c ∈ classes, μ.expect (fun x => f x * μ.expect (fun y =>
        (∑ S ∈ cls Ex c.1 c.2, ∏ e ∈ S, chiPair sgn e x y) * h y)) := by
    simp_rw [hsplit, sum_mul]
    rw [← leaf_expect_finset_sum]
    refine μ.expect_congr fun x => ?_
    rw [leaf_expect_finset_sum, mul_sum]
  rw [hlin]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul, sum_mul]
  apply sum_le_sum
  intro c hc
  have v := hv c hc
  have hpos := hq.trans_le hqp
  have hpE := (gpEhat_anti H 36 hq hqp).trans_lt he
  have hb := gr_extraction_leaf_twoCycles_graded hW hp2 h4 H sgn hsgn hanti hne
    (by decide : Fintype.card (Fin 36) ≤ 36) (fun i => grGraded_le_gpEhat H hpos 36 i) hpE
    Ex c.1 c.2 hEx (hpart.1 c hc) (rec c).w v.witness v.twoCycles (rec c).Cx (rec c).Cz
    v.cover (rec c).ordX (rec c).ordZ v.injX v.injZ v.segX0 v.segZ0 v.segX1 v.segZ1 f h
  have hcost := gpLeafCoef_anti H sgn hq hqp he Ex c (rec c)
  refine hb.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcost (pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _))
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)))
  unfold gpLeafCoef
  ring_nf
  rfl

/-- The three degree bins of the restricted operator on its actual root family. -/
noncomputable def partialPolynomial (H : OrientedGraph (Fin 36)) (q r : ℝ)
    (os : List LeafOutput) (even odd : LeafOutput → ℕ) : ℝ :=
  ∑ k ∈ ({2,3,4} : Finset ℕ), dyadicPrice k (weightSum os k even) (weightSum os k odd) *
    completionFactor H q 36 k * r^k

private theorem partial_coefficient_bound {G : Consts} (hT : G.WellFormedT)
    {cs : List CertificateChunk} {last : ℕ} (h : ChunksAccepted G last cs)
    (H : OrientedGraph (Fin 36)) (sgn : Fin 36 → Fin 36 → ℤ) (j : Fin 19)
    {r : ℝ} (hr : 0 ≤ r) (he : gpEhat H (ll20Row j).1 36 < 1) (even odd : LeafOutput → ℕ)
    (hcost : ∀ o ∈ chunksOutputs G last cs,
      outputPrice G H sgn j o ≤ dyadicPrice o.k (even o) (odd o)) :
    let os := chunksOutputs G last cs
    let records := outputRecordFunction G os
    ∑ c ∈ outputsFamily os, r^(records c).k *
      gpLeafCoef H sgn (ll20Row j).1 36 (decT G.ET) c (records c) ≤
        partialPolynomial H (ll20Row j).1 r os even odd := by
  intro os records
  have hn := chunksOutputs_nodup hT h
  have hs : ∀ c ∈ outputsFamily os, (records c).k ∈ ({2,3,4} : Finset ℕ) := by
    intro c hc
    simpa only [mem_insert, mem_singleton] using
      (outputRecords_size hn (fun _ ho => chunksOutputs_sound ho) hc)
  unfold partialPolynomial
  rw [← sum_fiberwise_of_maps_to (g := fun c => (records c).k) (t := ({2,3,4} : Finset ℕ)) hs]
  apply sum_le_sum
  intro k _
  let S := (outputsFamily os).filter (fun c => (records c).k = k)
  change ∑ c ∈ S, _ ≤ _
  calc
    _ = (∑ c ∈ S, gpLeafCoef H sgn (ll20Row j).1 36 (decT G.ET) c (records c)) * r^k := by
      rw [sum_mul]
      apply sum_congr rfl
      intro c hc
      rw [(mem_filter.mp hc).2, mul_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr _)
      rw [show (∑ c ∈ S, gpLeafCoef H sgn (ll20Row j).1 36 (decT G.ET) c (records c)) =
        (∑ c ∈ S, historicalLeafPrice H sgn (ll20Row j).1 (decT G.ET) c (records c)) *
           completionFactor H (ll20Row j).1 36 k by
        unfold S completionFactor
        rw [sum_gpLeafCoef, mul_div_assoc]]
      apply mul_le_mul_of_nonneg_right _ (completionFactor_nonneg H _ 36 k he)
      change (∑ c ∈ (outputsFamily (chunksOutputs G last cs)).filter _,
        historicalLeafPrice H sgn (ll20Row j).1 (decT G.ET) c (outputRecordFunction G _ c)) ≤ _
      rw [checked_class_price_sum hT h]
      exact outputPriceSum_le _ _ _ _ (fun o ho hk => (hcost o ho).trans_eq (by rw [hk]))

/-- The physical half-labellings are pulled back by their fixed coordinate equivalence. -/
noncomputable def partialKernel {V : Type*} {p : ℕ} [Fact p.Prime] (G : Consts)
    (cs : List CertificateChunk) (e : Fin 36 ≃ V) (sgn : Fin 36 → Fin 36 → ℤ)
    (x y : V → ZMod p) : ℝ :=
  ∑ S ∈ chunksFamily G cs, ∏ a ∈ S, chiPair sgn a (x ∘ e) (y ∘ e)

open SpectralD in
/-- A checked portion of a forest already bounds its own real and complex operators. -/
theorem partial_operator_bounds {G : Consts} (hT : G.WellFormedT) (hcoh : G.Coherent)
    (htables : ValidComponentTables G) {cs : List CertificateChunk} {last : ℕ}
    (h : ChunksAccepted G last cs) (H : OrientedGraph (Fin 36)) (sgn : Fin 36 → Fin 36 → ℤ)
    (hsgn : ∀ j k, sgn j k = 0 ∨ sgn j k = 1 ∨ sgn j k = -1)
    (hanti : ∀ j k, sgn k j = -sgn j k) (hEx : ∀ e ∈ decT G.ET, sgn e.1 e.2 ≠ 0)
    {V : Type*} [Fintype V] [DecidableEq V] (H' : OrientedGraph V) (e : Fin 36 ≃ V)
    (heq : ∀ u v, (u,v) ∈ H.E ↔ (e u,e v) ∈ H'.E) (j : Fin 19)
    {p : ℕ} [Fact p.Prime] (hW : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hp : ((ll20Row j).1 : ℝ) ≤ p) (he : gpEhat H (ll20Row j).1 36 < 1)
    (hne : (injLabellings (ZMod p) H).Nonempty) (hne' : (injLabellings (ZMod p) H').Nonempty)
    (even odd : LeafOutput → ℕ)
    (hcost : ∀ o ∈ chunksOutputs G last cs,
      outputPrice G H sgn j o ≤ dyadicPrice o.k (even o) (odd o)) :
    let μ := graphLaw H' hne'
    let K := partialKernel (p := p) G cs e sgn
    let B := partialPolynomial H (ll20Row j).1 (Real.sqrt p)⁻¹ (chunksOutputs G last cs) even odd
    ‖LinearMap.toContinuousLinearMap (Spectral.kernelOp μ K)‖ ≤ B ∧
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC μ.weight K)‖ ≤ B := by
  intro μ K B
  have hr := inv_nonneg.mpr (Real.sqrt_nonneg (p : ℝ))
  have hB : 0 ≤ B := by
    apply sum_nonneg
    intro k _
    have hd : 0 ≤ dyadicPrice k (weightSum (chunksOutputs G last cs) k even) (weightSum (chunksOutputs G last cs) k odd) := by
      unfold dyadicPrice; positivity
    exact mul_nonneg (mul_nonneg hd (completionFactor_nonneg H _ 36 k he)) (pow_nonneg hr _)
  have hlow := low_of_historical_anchor j hp
  have hq : 0 < ((ll20Row j).1 : ℝ) := by exact_mod_cast
      (lt_of_lt_of_le (by norm_num : (0 : ℚ) < 2^47) (ll20Anchors_sorted j).1)
  let os := chunksOutputs G last cs
  have ht : IsExactPartition (decT G.ET) (outputsFamily os) (chunksFamily G cs) := by
    unfold outputsFamily os
    rw [chunksOutputs_data]
    exact (chunks_tiling hT h).isExactPartition
  have hv := fun c (hc : c ∈ outputsFamily os) => outputRecords_valid (chunksOutputs_nodup hT h) _
    (fun _ ho => chunksOutput_valid hT hcoh htables h ho) hc
  have hR : ∀ v, ‖Spectral.kernelOp μ K v‖ ≤ B * ‖v‖ := by
    apply Cx.kernelOp_norm_le_of_bilinear _ _ hB
    intro f g
    have bound := family_form hW (by omega) h4 H sgn hsgn hanti hne _ hEx _ ht hv hq hp he
      (fun x => f (x ∘ e.symm)) (fun y => g (y ∘ e.symm))
    have price := partial_coefficient_bound hT h H sgn j hr he even odd hcost
    have final := bound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right price
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    unfold μ
    rw [Cuts.graphLaw_iso H H' e heq hne hne',
      Cuts.graphLaw_iso H H' e heq hne hne' (fun x => f x ^ 2),
      Cuts.graphLaw_iso H H' e heq hne hne' (fun x => g x ^ 2)]
    refine le_of_eq_of_le (congrArg abs ((graphLaw H hne).expect_congr (fun x => ?_))) final
    congr 1
    rw [Cuts.graphLaw_iso H H' e heq hne hne']
    apply (graphLaw H hne).expect_congr
    intro y
    simp only [K, partialKernel, Function.comp_def, Equiv.symm_apply_apply]
  exact ⟨ContinuousLinearMap.opNorm_le_bound _ hB hR, ContinuousLinearMap.opNorm_le_bound _ hB
    (kernelOpC_norm_le_of_real _ _ hB hR)⟩

end Sarkozy.HistoricalForest
