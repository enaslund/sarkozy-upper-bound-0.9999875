module

public import Sarkozy.UpperCapsPaper.NonstarTables

/-! # The historical LL22 partition and its physical nonstar operator

The finite obligations below use the historical partition, its witness records and its
parity sums. The separate exhaustive checker verifies those obligations on the leaf stream.
-/

@[expose] public section

namespace Sarkozy.UpperCapsPaper

open Finset Sarkozy.Labellings Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.F3Kernel

/-- Historical LL22 coefficient for anchor j and witness size k. -/
def historicalEntry22 (j : Fin 19) (k : ℕ) : HistoricalSums.Entry :=
  HistoricalSums.ll22.getD (3*j.val + (k-2)) default

noncomputable def historicalCap22 (j : Fin 19) (k : ℕ) : ℝ :=
  let e := historicalEntry22 j k
  (e.numerator : ℝ)/e.denominator

/-- The operator estimate uses the three decimal endpoints in the published file. -/
noncomputable def historicalPolynomial22 (j : Fin 19) (r : ℝ) : ℝ :=
  ∑ k ∈ ({2,3,4} : Finset ℕ), historicalCap22 j k * r^k

private theorem entry22_coordinates (j : Fin 19) (k : ℕ) (hk : k ∈ ({2,3,4} : Finset ℕ)) :
    ((historicalEntry22 j k).anchor : ℝ) = ((ll20Row j).1 : ℝ) ∧
    (historicalEntry22 j k).size = k ∧ historicalEntry22 j k ∈ HistoricalSums.ll22 := by
  have h (t : Fin 3) := ll22_historical_coordinates j t
  have ha (t : Fin 3) := congrArg (fun q : ℚ => (q : ℝ)) (h t).1
  have hk' : k = 2 ∨ k = 3 ∨ k = 4 := by simpa using hk
  have hlen : 3*j.val+(k-2) < HistoricalSums.ll22.length := by
    rw [HistoricalSums.ll22_checks.1]
    have := j.isLt
    omega
  refine ⟨?_,?_,?_⟩
  · rcases hk' with rfl | rfl | rfl
    · exact_mod_cast ha 0
    · exact_mod_cast ha 1
    · exact_mod_cast ha 2
  · rcases hk' with rfl | rfl | rfl
    · exact (h 0).2
    · exact (h 1).2
    · exact (h 2).2
  · rw [historicalEntry22, List.getD_eq_getElem _ _ hlen]
    apply List.getElem_mem

/-- The exact finite input supplied by the LL22 leaf replay. The same partition
and records price the 19 anchors. -/
structure HistoricalPartition22 where
  classes : Finset (Finset (Fin 36 × Fin 36) × Finset (Fin 36 × Fin 36))
  partition : IsExactPartition (decT LL22.ET) classes (nonstars (decT LL22.ET))
  record : Finset (Fin 36 × Fin 36) × Finset (Fin 36 × Fin 36) → LeafRecordData (Fin 36)
  valid : ∀ c ∈ classes, (record c).Valid (decT LL22.ET) c
  size_mem : ∀ c ∈ classes, (record c).k ∈ ({2,3,4} : Finset ℕ)
  price : ∀ (j : Fin 19) (k : ℕ), k ∈ ({2,3,4} : Finset ℕ) →
    ∑ c ∈ classes.filter (fun c => (record c).k = k),
      historicalLeafPrice GraphData.graph22 GraphData.sign22 (ll20Row j).1 (decT LL22.ET) c (record c)
      ≤ parityPrice (historicalEntry22 j k)

open SpectralD in
theorem HistoricalPartition22.form (P : HistoricalPartition22) (j : Fin 19) {p : Nat}
    [Fact p.Prime] (hW : WeilBound (ZMod p)) (hp2 : p ≠ 2) (h4 : FourCycleBound p)
    (hp : ((ll20Row j).1 : ℝ) ≤ p) (hne : (injLabellings (ZMod p) Root.LL22.G).Nonempty)
    (f h : (Root.LL22.cut.Half → ZMod p) → ℝ) :
    |(Root.LL22.halfLaw hne).expect (fun x => f x * (Root.LL22.halfLaw hne).expect
      (fun y => Cx.nsKer Root.LL22 x y * h y))| ≤
    historicalPolynomial22 j (Real.sqrt p)⁻¹ *
      Real.sqrt ((Root.LL22.halfLaw hne).expect (fun x => f x ^ 2)) *
      Real.sqrt ((Root.LL22.halfLaw hne).expect (fun x => h x ^ 2)) := by
  classical
  let Q : ℝ := (ll20Row j).1
  have hQlo : (2 : ℝ)^46 ≤ Q := by
    dsimp only [Q]
    exact_mod_cast ((by norm_num : (2 : ℚ)^46 ≤ 2^47).trans (ll20Anchors_sorted j).1)
  have hQ : 0 < Q := lt_of_lt_of_le (by positivity) hQlo
  have hsqrt : Real.sqrt ((2:ℝ)^46) = 2^23 := by
    apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).mpr
    norm_num
  have hS1 : gpEhat GraphData.graph22 Q 36 < 1 := by
    refine (gpEhat_anti GraphData.graph22 36 (by positivity) hQlo).trans_lt ?_
    refine ((grErr_graded (q := (2:ℝ)^46) (by positivity) 36).mono 36 (by norm_num)
      _ _ GraphData.degree22_sup).trans_lt ?_
    rw [gp_grGraded_eq (by positivity), hsqrt]
    norm_num [gradedA, gradedB]
  let r := (Real.sqrt (p : ℝ))⁻¹
  have hr : 0 ≤ r := by dsimp [r]; positivity
  let cost c := gpLeafCoef GraphData.graph22 GraphData.sign22 Q 36 (decT LL22.ET) c (P.record c)
  have hg (k : ℕ) (hk : k ∈ ({2,3,4} : Finset ℕ)) :
      (∑ c ∈ P.classes.filter (fun c => (P.record c).k = k), cost c) ≤ historicalCap22 j k := by
    obtain ⟨hanchor,hsize,hentry⟩ := entry22_coordinates j k hk
    apply le_trans _ (HistoricalSums.ll22_coefficient_le _ hentry)
    rw [historical_price_graph22 _ (hanchor.trans_gt hQ), hanchor, hsize]
    unfold cost
    rw [sum_gpLeafCoef]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (P.price j k hk) (sq_nonneg _))
      (pow_nonneg (sub_nonneg.mpr hS1.le) _)
  have hs : P.classes.image (fun c => (P.record c).k) ⊆ ({2,3,4} : Finset ℕ) := by
    intro k hk
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hk
    exact P.size_mem c hc
  have hprice : (∑ k ∈ P.classes.image (fun c => (P.record c).k),
      (∑ c ∈ P.classes.filter (fun c => (P.record c).k = k), cost c) * r^k) ≤
      historicalPolynomial22 j r := by
    apply (sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hg k (hs hk)) (pow_nonneg hr _)).trans
    apply sum_le_sum_of_subset_of_nonneg hs
    intro k _ _
    unfold historicalCap22
    positivity
  have hhalf := Root.LL22.half_nonempty hne
  have hcoord := GraphData.pullbackGraph_nonempty _ GraphData.equiv22 hhalf
  have hb := nonstar_bound_equiv GraphData.graph22 Root.LL22.halfGraph
    GraphData.equiv22 (GraphData.mem_pullbackGraph _ _) hcoord hhalf
    (decT LL22.ET) GraphData.sign22 Root.LL22.sgn (fun _ _ => rfl)
    (fun u v => (gp_extraction_leaf_partition_grouped hW hp2 h4 GraphData.graph22 GraphData.sign22
      GraphData.sign22_values GraphData.sign22_antisymm hcoord (by decide : Fintype.card (Fin 36) ≤ 36)
      (decT LL22.ET) (fun _ he => GraphData.sign22_cross he) P.classes P.partition P.record P.valid
      hQ hp hS1 u v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprice
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))) f h
  rw [GraphData.cross22_map] at hb
  simp only [Cx.nsKer_eq]
  exact hb

open SpectralD in
/-- Both physical operator norms, with the same historical price. -/
theorem HistoricalPartition22.operator_bounds (P : HistoricalPartition22) (j : Fin 19) {p : Nat}
    [Fact p.Prime] (hW : WeilBound (ZMod p)) (hp2 : p ≠ 2) (h4 : FourCycleBound p)
    (hp : ((ll20Row j).1 : ℝ) ≤ p) (hne : (injLabellings (ZMod p) Root.LL22.G).Nonempty) :
    let B := historicalPolynomial22 j (Real.sqrt p)⁻¹
    ‖LinearMap.toContinuousLinearMap (Cx.nsOp Root.LL22 hne)‖ ≤ B ∧
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC (Root.LL22.halfLaw hne).weight
      (Cx.nsKer (p := p) Root.LL22))‖ ≤ B := by
  intro B
  have hB : 0 ≤ B := by
    apply sum_nonneg
    intro k _
    unfold historicalCap22
    positivity
  have hR : ∀ v, ‖Cx.nsOp Root.LL22 hne v‖ ≤ B * ‖v‖ := by
    apply Cx.kernelOp_norm_le_of_bilinear _ _ hB
    exact P.form j hW hp2 h4 hp hne
  exact ⟨ContinuousLinearMap.opNorm_le_bound _ hB hR, ContinuousLinearMap.opNorm_le_bound _ hB
    (kernelOpC_norm_le_of_real _ _ hB hR)⟩

end Sarkozy.UpperCapsPaper
