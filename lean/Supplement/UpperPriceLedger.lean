module

public import Sarkozy.HsumProof.Ledgers
public import Supplement.UpperScaleNormalizer

/-! The refined changed-state ledger of §33.2, with the folded deletions retained. -/

@[expose] public section

open Finset

namespace Sarkozy.RecordInduction.UpperPrice

open Sarkozy.PartV Sarkozy.UpperComparison Sarkozy.HsumProof

/-- Six replacement caps, two rebates and the original entries in the other states. -/
def stateCap (k : Fin 310) (t : PType × PType) : ℚ × ℚ :=
  match t with
  | (.D, .D) => (8.873538, 6.087447)
  | (.D, .S) => (7.193144, 5.748158)
  | (.S, .D) => (5.997372, 5.173918)
  | (.S, .S) => (4.832, 4.832)
  | (.L, .C) => (1.162, 1.0024)
  | (.C, .L) => (1.8972, 2.0056)
  | (.L, .R) => (ledS k t - 4.2612, ledA k t - 4.0668)
  | (.R, .L) => (ledS k t - 2.9322, ledA k t - 1.4466)
  | _ => (ledS k t, ledA k t)

def symQ (k : Fin 310) (d : ℕ) : ℚ :=
  (∑ t : PType × PType, if stateDeg t + 1 = d then wOfQ k (true, t) * (stateCap k t).1 else 0) +
    ∑ key : Bool × (PType × PType), (delTab d key : ℚ) * wOfQ k key

def skewQ (k : Fin 310) (d : ℕ) : ℚ :=
  ∑ t : PType × PType, if stateDeg t + 1 = d then wOfQ k (true, t) * (stateCap k t).2 else 0

theorem coefS_le (k : Fin 310) (Cs Ca : UpIdx → ℝ) (hCs : ∀ i, 0 ≤ Cs i) (hCa : ∀ i, 0 ≤ Ca i)
    (hL : ∀ t, ∑ ρ ∈ changedOf t, Cs ρ ≤ ((stateCap k t).1 : ℝ)) {d : ℕ} (hd : d ∈ Finset.Icc 3 7) :
    (upperLedger (UpperRecords.bandWeights k) Cs Ca hCs hCa).coefS d ≤ (symQ k d : ℝ) := by
  unfold RecordLedger.coefS RecordLedger.changed RecordLedger.deleted
  change ∑ ρ ∈ (univ.filter fun ρ : UpIdx => upperFate ρ = .changed).filter
      (fun ρ => upperDeg ρ + 1 = d), upperWeight (UpperRecords.bandWeights k) ρ * Cs ρ +
    ∑ ρ ∈ (univ.filter fun ρ : UpIdx => upperFate ρ = .deleted).filter
      (fun ρ => upperDeg ρ = d), upperWeight (UpperRecords.bandWeights k) ρ ≤ _
  rw [changed_sum_eq, deleted_sum_eq]
  unfold symQ
  push_cast
  apply add_le_add
  · apply sum_le_sum
    intro t _
    split_ifs
    · have hw := wOfQ_cast k (true, t)
      simp only [wOf] at hw
      rw [Rat.cast_mul, hw]
      exact mul_le_mul_of_nonneg_left (hL t) ((UpperRecords.bandWeights k).w_nonneg _ _)
    · rw [Rat.cast_zero]
  · apply le_of_eq
    refine sum_congr rfl fun key _ => ?_
    rw [delCnt_eq d hd key, wOfQ_cast]

theorem coefA_le (k : Fin 310) (Cs Ca : UpIdx → ℝ) (hCs : ∀ i, 0 ≤ Cs i) (hCa : ∀ i, 0 ≤ Ca i)
    (hL : ∀ t, ∑ ρ ∈ changedOf t, Ca ρ ≤ ((stateCap k t).2 : ℝ)) (d : ℕ) :
    (upperLedger (UpperRecords.bandWeights k) Cs Ca hCs hCa).coefA d ≤ (skewQ k d : ℝ) := by
  unfold RecordLedger.coefA RecordLedger.changed
  change ∑ ρ ∈ (univ.filter fun ρ : UpIdx => upperFate ρ = .changed).filter
      (fun ρ => upperDeg ρ + 1 = d), upperWeight (UpperRecords.bandWeights k) ρ * Ca ρ ≤ _
  rw [changed_sum_eq]
  unfold skewQ
  push_cast
  apply sum_le_sum
  intro t _
  split_ifs
  · have hw := wOfQ_cast k (true, t)
    simp only [wOf] at hw
    rw [Rat.cast_mul, hw]
    exact mul_le_mul_of_nonneg_left (hL t) ((UpperRecords.bandWeights k).w_nonneg _ _)
  · rw [Rat.cast_zero]

end Sarkozy.RecordInduction.UpperPrice
