module

public import Sarkozy.UpperCapsPaper.HistoricalSums
public import Sarkozy.F3Kernel.GraphWeights

/-!
# Historical parity sums in the physical LL20 and LL22 graph coordinates

The exact vertex degrees identify the analytic full-row factor and worst denominator
in each completed historical price. Grouping the graded leaf coefficients by witness
size leaves a single sum of the rounded weights of the individual witnesses.
-/

@[expose] public section

namespace Sarkozy.UpperCapsPaper

open Finset Sarkozy Sarkozy.Labellings Sarkozy.Extraction Sarkozy.ExtractionK

open F3Kernel.GraphData in
/-- The internal-degree multiplicities used by the historical full-row factor. -/
theorem historical_degree_profiles :
    (univ.filter (fun i => (univ.filter (fun j => internal20 i j = true)).card = 8)).card = 12 ∧
    (univ.filter (fun i => (univ.filter (fun j => internal20 i j = true)).card = 10)).card = 24 ∧
    (∀ i, (univ.filter (fun j => internal22 i j = true)).card = 10) := by
  decide +kernel

open F3Kernel.GraphData in
private theorem all_degree20 (i : Fin 36) : rowsDeg0 graph20 i ∈ ({8, 10} : Finset ℕ) := by
  have h : ∀ i, (univ.filter (fun j => internal20 i j = true)).card ∈ ({8, 10} : Finset ℕ) := by
    decide +kernel
  simpa only [rowsDeg0, rowsAdj, internal20_eq, F3Kernel.graphAdj, or_comm] using h i

open F3Kernel.GraphData in
private theorem all_degree22 (i : Fin 36) : rowsDeg0 graph22 i = 10 := by
  simpa only [rowsDeg0, rowsAdj, internal22_eq, F3Kernel.graphAdj, or_comm] using historical_degree_profiles.2.2 i

open F3Kernel.GraphData in
private theorem rows_product20 (f : ℕ → ℝ) :
    ∏ i, f (rowsDeg0 graph20 i) = f 8 ^ 12 * f 10 ^ 24 := by
  classical
  have h := prod_fiberwise_of_maps_to' (fun i (_ : i ∈ univ) => all_degree20 i) f
  have hc : (univ.filter (fun i => rowsDeg0 graph20 i = 8)).card = 12 ∧
      (univ.filter (fun i => rowsDeg0 graph20 i = 10)).card = 24 := by
    simpa only [rowsDeg0, rowsAdj, internal20_eq, F3Kernel.graphAdj, or_comm] using
      And.intro historical_degree_profiles.1 historical_degree_profiles.2.1
  rw [← h]
  simp [hc.1, hc.2]

open F3Kernel.GraphData in
private theorem max_degree20 : univ.sup (rowsDeg0 graph20) = 10 := by
  have h : (univ.filter (fun i => rowsDeg0 graph20 i = 10)).card = 24 := by
    simpa only [rowsDeg0, rowsAdj, internal20_eq, F3Kernel.graphAdj, or_comm] using historical_degree_profiles.2.1
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (univ.filter (fun i => rowsDeg0 graph20 i = 10)).card by omega)
  apply le_antisymm degree20_sup
  rw [← (mem_filter.mp hi).2]
  exact le_sup (f := rowsDeg0 graph20) (mem_univ i)

private theorem graded_8_10 {q : ℝ} (hq : 0 < q) :
    grGraded q 8 36 = 642 * (1 / √q) + 9343 / q ∧
    grGraded q 10 36 = 3586 * (1 / √q) + 37375 / q := by
  constructor <;> rw [gp_grGraded_eq hq, inv_pow, Real.sq_sqrt hq.le] <;>
    norm_num [gradedA, gradedB, div_eq_mul_inv]

/-- Before the graph-wide denominators and row-density factors are applied, the archived
leaf sum has two parity components and 2(36 − k) individually scaled factors. -/
noncomputable def parityPrice (e : HistoricalSums.Entry) : ℝ :=
  (e.evenSum + Real.sqrt 2 * e.oddSum) / 2^(96*(36-e.size))

private theorem factor_price (e d u v s t : ℝ) (n m k : ℕ) :
    (e * u ^ (2*n) * v ^ (2*m)) / (d * s^(2*n) * t^(2*m+k)) =
    e / d * ((u/s)^n * (v/t)^m)^2 / t^k := by
  simp only [div_eq_mul_inv, mul_inv_rev, mul_pow, inv_pow, pow_add, ← pow_mul]
  rw [Nat.mul_comm n 2, Nat.mul_comm m 2]
  ring

open F3Kernel.GraphData in
theorem historical_price_graph20 (e : HistoricalSums.Entry) (hq : 0 < (e.anchor : ℝ)) :
    HistoricalSums.coefficient 12 24 e =
      parityPrice e * grRowsR graph20 (grGraded e.anchor) 36 univ ^ 2 /
        (1 - gpEhat graph20 e.anchor 36)^e.size := by
  simp only [grRowsR, gpEhat, max_degree20, Nat.cast_ofNat]
  rw [rows_product20 (fun t => (1 + grGraded e.anchor t 36) / (1 - grGraded e.anchor t 36))]
  simp only [(graded_8_10 hq).1, (graded_8_10 hq).2]
  unfold HistoricalSums.coefficient parityPrice
  exact factor_price _ _ _ _ _ _ 12 24 e.size

open F3Kernel.GraphData in
theorem historical_price_graph22 (e : HistoricalSums.Entry) (hq : 0 < (e.anchor : ℝ)) :
    HistoricalSums.coefficient 0 36 e =
      parityPrice e * grRowsR graph22 (grGraded e.anchor) 36 univ ^ 2 /
        (1 - gpEhat graph22 e.anchor 36)^e.size := by
  have hmax : univ.sup (rowsDeg0 graph22) = 10 := le_antisymm degree22_sup
    ((all_degree22 0).ge.trans (le_sup (f := rowsDeg0 graph22) (mem_univ 0)))
  simp only [grRowsR, gpEhat, hmax, all_degree22, prod_const, card_univ, Fintype.card_fin,
    Nat.cast_ofNat, (graded_8_10 hq).2]
  unfold HistoricalSums.coefficient parityPrice
  simpa only [pow_zero, one_mul] using (factor_price
    (e.evenSum + Real.sqrt 2 * e.oddSum) (2^(96*(36-e.size)))
    (1 + (642 * (1 / √(e.anchor : ℝ)) + 9343 / e.anchor))
    (1 + (3586 * (1 / √(e.anchor : ℝ)) + 37375 / e.anchor))
    (1 - (642 * (1 / √(e.anchor : ℝ)) + 9343 / e.anchor))
    (1 - (3586 * (1 / √(e.anchor : ℝ)) + 37375 / e.anchor)) 0 36 e.size)

/-- The part of a leaf's price that varies with its exponent, covers and insertion orders.
The root-wide density and witness denominator are common to all leaves of the same size. -/
noncomputable def historicalLeafPrice (G : OrientedGraph (Fin 36)) (sgn : Fin 36 → Fin 36 → ℤ)
    (q : ℝ) (edges : Finset (Fin 36 × Fin 36))
    (c : Finset (Fin 36 × Fin 36) × Finset (Fin 36 × Fin 36)) (r : LeafRecordData (Fin 36)) : ℝ :=
  let free := edges \ (c.1 ∪ c.2)
  Real.sqrt (2 ^ (recordExp G free (witV r.w) (witW r.w) r.ordX r.ordZ +
      2 * twoCycleCount (witnessIdx c.1 r.w)) *
    grLeafProd G sgn (grGraded q) q 36 (gpEhat G q 36) free (witV r.w) (witW r.w)
      r.Cx r.Cz r.ordX r.ordZ)

theorem sum_gpLeafCoef (G : OrientedGraph (Fin 36)) (sgn : Fin 36 → Fin 36 → ℤ)
    (q : ℝ) (edges : Finset (Fin 36 × Fin 36))
    (classes : Finset (Finset (Fin 36 × Fin 36) × Finset (Fin 36 × Fin 36)))
    (records : Finset (Fin 36 × Fin 36) × Finset (Fin 36 × Fin 36) → LeafRecordData (Fin 36))
    (k : ℕ) :
    ∑ c ∈ classes.filter (fun c => (records c).k = k), gpLeafCoef G sgn q 36 edges c (records c) =
    (∑ c ∈ classes.filter (fun c => (records c).k = k), historicalLeafPrice G sgn q edges c (records c)) *
      grRowsR G (grGraded q) 36 univ ^ 2 / (1 - gpEhat G q 36)^k := by
  rw [sum_mul, sum_div]
  apply sum_congr rfl
  intro c hc
  rw [← (mem_filter.mp hc).2]
  rfl

end Sarkozy.UpperCapsPaper
