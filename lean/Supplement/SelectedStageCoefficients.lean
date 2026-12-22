module

public import Supplement.SelectedStageData

/-! Rational majorants for the normalized first-stage coefficients of §32.
The degree-two and degree-three charges are evaluated at the middle anchor.
The reciprocal of the full middle polynomial is retained separately on
every piece. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Selected.StagePrice
open Finset Sarkozy.PartV Sarkozy.MiddleRecords
open CompletionData

def radialLo (i : Fin 33) : ℚ :=
  (((10^120 / pieceStop i : ℕ).sqrt : ℕ) : ℚ) / 10^60

def radialHi (i : Fin 33) : ℚ :=
  (((10^120 / pieceStart i : ℕ).sqrt + 1 : ℕ) : ℚ) / 10^60

def mass (i : Fin 33) (r : ℚ) : ℚ :=
  let W := record i
  1 + (5*W.wD+W.vL)*r + (6*W.wR+5*W.vD)*r^2 +
    (2*W.wC+6*W.vR)*r^3 + 2*W.vC*r^4

def normalize (i : Fin 33) : ℚ :=
  (⌈(10^60:ℚ) / mass i (radialLo i)⌉₊ : ℚ) / 10^60

def sharpConst (i : Fin 33) : ℚ :=
  let q := 1 / (pieceStart i : ℚ)
  (1+5*q)/((1-3*q)*(1+q)) + q*radialHi i/((1-3*q)*(1-2*q))

inductive Cost | gram | stage | sharpTag | variationTag

def second (i : Fin 33) : Cost → ℚ
  | .gram => 2*(record i).vD
  | .stage | .variationTag => 4*(record i).vD
  | .sharpTag => 0

def third (i : Fin 33) : Cost → ℚ
  | .gram => 2*(record i).vD*((record i).f₁+(record i).h₁) +
      12*(record i).wD/(1-3/(pieceStart i:ℚ))
  | .stage => 2*|(record i).f₁+(record i).h₁| *(record i).vD
  | .sharpTag => 2*(record i).vD*sharpConst i
  | .variationTag => 0

def ceiling : Cost → ℚ
  | .gram => gramLog
  | .stage => stageLog
  | .sharpTag => sharp
  | .variationTag => variation

def costTerm (k : Cost) (i : Fin 33) : ℚ :=
  normalize i * (second i k * cap2 i + third i k * cap3 i)

private def roundedTerm (k : Cost) (i : Fin 33) : ℚ :=
  (⌈10^55 * costTerm k i⌉₊ : ℚ) / 10^55

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem pieceChecks : ∀ i : Fin 33,
    0 ≤ radialLo i ∧ 0 < radialHi i ∧ radialLo i ^ 2 * pieceStop i ≤ 1 ∧
    1 ≤ radialHi i ^ 2 * pieceStart i ∧ 0 ≤ normalize i ∧
    1 ≤ normalize i * mass i (radialLo i) ∧ 0 ≤ cap2 i ∧ 0 ≤ cap3 i := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
theorem coeff_nonneg (k : Cost) : ∀ i : Fin 33, 0 ≤ second i k ∧ 0 ≤ third i k := by
  cases k <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
private theorem chargesChecked (k : Cost) :
    reprice * ∑ i, roundedTerm k i ≤ ceiling k := by cases k <;> decide +kernel

theorem costSum (k : Cost) : reprice * ∑ i, costTerm k i ≤ ceiling k := by
  apply le_trans _ (chargesChecked k)
  apply mul_le_mul_of_nonneg_left _ (by norm_num [reprice] : 0 ≤ reprice)
  apply sum_le_sum
  intro i _
  apply (le_div_iff₀ (by norm_num : (0:ℚ) < 10^55)).mpr
  simpa [mul_comm] using (Nat.le_ceil (10^55 * costTerm k i))

end Sarkozy.RecordInduction.Selected.StagePrice
