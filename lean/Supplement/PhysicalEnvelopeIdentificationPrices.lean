module

public import Supplement.PhysicalEnvelopeIdentificationSchedule
public import Sarkozy.TailPrices.Caps

/-! Exact weighted tail polynomials on the manuscript's twelve-query schedule. -/

@[expose] public section

namespace Sarkozy.RecordInduction.TailIdentification

open Finset Sarkozy.PartV Sarkozy.UpperComparison Sarkozy.TailPrices

/-- On the full record index, the all-prime table is positive precisely on the records to repair. -/
theorem cap_support : ∀ i : UpIdx, paperFate i = .changed ↔ 0 < tailCapQ i := by
  decide +kernel

private def byDegree (s : Finset UpIdx) (w : UpIdx → ℚ) (d : ℕ) :=
  ∑ i ∈ s.filter (fun i => upperDeg i = d), w i

private def changed := univ.filter (fun i : UpIdx => paperFate i = .changed)
private def deleted := univ.filter (fun i : UpIdx => paperFate i = .deleted)
private def capWeight (i : UpIdx) := tailWQ i * tailCapQ i

private theorem sum_by_degree (s : Finset UpIdx) (ds : Finset ℕ) (w : UpIdx → ℚ)
    (degree : ∀ i ∈ s, upperDeg i ∈ ds) (r : ℝ) :
    ∑ i ∈ s, (w i : ℝ) * r ^ upperDeg i = ∑ d ∈ ds, (byDegree s w d : ℝ) * r ^ d := by
  rw [← sum_fiberwise_of_maps_to degree]
  refine sum_congr rfl fun d _ => ?_
  rw [byDegree, Rat.cast_sum, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [(mem_filter.mp hi).2]

private theorem cap_coefficients : byDegree changed capWeight 2 = 73056854152246473 / 12500000000 ∧
    byDegree changed capWeight 3 = 149151332035400049 / 68359375 := by decide +kernel

private theorem deleted_coefficients : byDegree deleted tailWQ 3 = 81606792 / 25 ∧
    byDegree deleted tailWQ 4 = 50638290432 / 5 ∧ byDegree deleted tailWQ 5 = 621170191872 / 5 ∧
    byDegree deleted tailWQ 6 = 1877429977088 / 7 ∧ byDegree deleted tailWQ 7 = 970455252992 / 7 := by
  decide +kernel

/-- The 94 recorded caps give exactly the published repair polynomial for every radius. -/
theorem repair_polynomial (r : ℝ) :
    ∑ i ∈ univ.filter (fun i : UpIdx => paperFate i = .changed),
      upCoeff tailWeights r i * tailCap i * r = piRep r := by
  have hdeg : ∀ i ∈ changed, upperDeg i ∈ ({2,3} : Finset ℕ) := by decide +kernel
  change ∑ i ∈ changed, _ = _
  rw [← sum_mul]
  have hterm (i : UpIdx) : upCoeff tailWeights r i * tailCap i = (capWeight i : ℝ) * r^upperDeg i := by
    rw [upCoeff_tail]
    simp only [capWeight,Rat.cast_mul,tailCap]
    ring
  simp only [hterm]
  rw [sum_by_degree _ _ _ hdeg, sum_insert (by decide), sum_singleton,cap_coefficients.1,cap_coefficients.2]
  norm_num [piRep,cRep3,cRep4]
  ring

/-- Recomputing all five deleted weights, including the extra folded pair, gives the
manuscript's deletion polynomial for every radius. -/
theorem deletion_polynomial (r : ℝ) :
    ∑ i ∈ univ.filter (fun i : UpIdx => paperFate i = .deleted),
      upCoeff tailWeights r i = piDel r := by
  have hdeg : ∀ i ∈ deleted, upperDeg i ∈ ({3,4,5,6,7} : Finset ℕ) := by decide +kernel
  change ∑ i ∈ deleted, _ = _
  simp only [upCoeff_tail]
  rw [sum_by_degree _ _ _ hdeg]
  obtain ⟨h3,h4,h5,h6,h7⟩ := deleted_coefficients
  simp only [sum_insert (by decide : 3 ∉ ({4,5,6,7} : Finset ℕ)),
    sum_insert (by decide : 4 ∉ ({5,6,7} : Finset ℕ)),sum_insert (by decide : 5 ∉ ({6,7} : Finset ℕ)),
    sum_insert (by decide : 6 ∉ ({7} : Finset ℕ)),sum_singleton,h3,h4,h5,h6,h7]
  norm_num [piDel,cDel3,cDel4,cDel5,cDel6,cDel7]
  ring

private theorem changed_weights : byDegree changed tailWQ 2 = 12434181 / 25 ∧
    byDegree changed tailWQ 3 = 4824148992 / 35 := by decide +kernel

/-- Even with the larger uniform repair coefficient, the two additional
degree-two records fit the same coarse envelope at all tail radii. -/
theorem coarse_repair_price {r : ℝ} (hr : 0 ≤ r) (ht : r ≤ 1 / 2^256) :
    ∑ i ∈ univ.filter (fun i : UpIdx => paperFate i = .changed),
      upCoeff tailWeights r i * (2^83 * r) ≤ 2^102 * r^3 := by
  have hdeg : ∀ i ∈ changed, upperDeg i ∈ ({2,3} : Finset ℕ) := by decide +kernel
  change ∑ i ∈ changed, _ ≤ _
  rw [← sum_mul]
  simp only [upCoeff_tail]
  rw [sum_by_degree _ _ _ hdeg, sum_insert (by decide), sum_singleton,changed_weights.1,changed_weights.2]
  push_cast
  have hc : (2:ℝ)^83 * (12434181/25 + 4824148992/35 * r) ≤ 2^102 := by
    have hx := mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ 4824148992/35)
    linarith only [hx,show (2:ℝ)^83 * (12434181/25 + 4824148992/35 * (1/2^256)) ≤ 2^102 by norm_num]
  convert mul_le_mul_of_nonneg_right hc (pow_nonneg hr 3) using 1
  ring

theorem normalized_deletion_bound {r : ℝ} (hr : 0 ≤ r) :
    ∑ i ∈ univ.filter (fun i : UpIdx => paperFate i = .deleted),
      upCoeff tailWeights r i / upPoly tailWeights r ≤ piDel r := by
  rw [← deletion_polynomial]
  exact sum_le_sum fun i _ => div_le_self (upCoeff_nonneg _ hr i) (one_le_upPoly _ hr)

end Sarkozy.RecordInduction.TailIdentification
