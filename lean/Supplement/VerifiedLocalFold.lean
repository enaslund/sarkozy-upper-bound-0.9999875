module

public import Sarkozy.BlockInputs.FoldDensity
public import Sarkozy.MiddleRecords.OldFCapCert

/-! # Reference fold caps at all 33 middle piece starts

The local coefficient is the paper's actual-old negative coefficient
`1 + (e_o(X) - 1) / ⌊√X⌋`. Rational enclosures of the three square
roots in `e_o` certify its inflation against the stored F21 cap.
-/

@[expose] public section

namespace Sarkozy.RecordInduction.VerifiedFold

open Sarkozy.PartV Sarkozy.BlockSpecPaper Sarkozy.BlockSpecPaper.AllpData
  Sarkozy.BlockInputs Sarkozy.MiddleRecords

def q (i : Fin 33) : ℚ := 1 / (pieceStart i : ℚ)
def r (i : Fin 33) : ℚ := 1 / ((pieceStart i).sqrt : ℚ)

/-- The paper's per-prime coefficient at the piece start. -/
noncomputable def coefficient (i : Fin 33) : ℝ :=
  1 + (eo (q i) (r i) - 1) * (r i : ℝ)

/-- Prime count allowed by the 585 log-length budget. -/
def count (i : Fin 33) : ℕ := ⌊585 / logLower (pieceStart i) (allpLog2 i)⌋₊

private def precision : ℕ := 10 ^ 64

private def sqrtLo (x : ℚ) : ℚ := (⌊x * precision ^ 2⌋₊.sqrt : ℚ) / precision
private def sqrtHi (x : ℚ) : ℚ := sqrtLo x + 1 / precision

private def eps (q : ℚ) := 2 * q / ((1 - 3 * q) * (1 - 4 * q))
private def gamma (q r : ℚ) :=
  1 + r * sqrtHi (1 + q) / (1 - q) +
    2 * (q / (1 - q) * sqrtHi (1 + 4 * q / (1 - 4 * q) ^ 2)) +
    q * r * (1 + 4 * q) / ((1 - q) * (1 - 4 * q)) +
    2 * q * r / (1 - q) + 4 * q ^ 2 / ((1 - q) * (1 - 4 * q))
private def collision (q r : ℚ) :=
  (56119 / 10000 * (1 + 2 * (r + q) / (1 - q) + 2 * q * (1 + r) / ((1 - q) * (1 - 2 * q))) +
    2 / ((1 - q) * (1 - 2 * q)) * (12 * r + q) + 288 * q / (1 - q)) / (1 - eps q) +
    17 * (2 * eps q / ((1 - eps q) * sqrtLo (1 - eps q)) + eps q ^ 2 / (1 - eps q) ^ 2)
private def remainder (q r : ℚ) :=
  2 / ((1 - q) * (1 - 2 * q) * (1 - eps q)) + collision q r +
    eps q ^ 2 / (1 - eps q) ^ 2 / q +
    (2 * eps q + eps q ^ 2) / (1 - eps q) ^ 2 / q * gamma q r * r
private def upperEo (q r : ℚ) :=
  remainder q r + 14 / (1 - 14 * q) * (gamma q r + remainder q r * r) * r
private def upperG (i : Fin 33) : ℚ := 1 + (upperEo (q i) (r i) - 1) * r i
private def density (i : Fin 33) : ℚ :=
  let X : ℚ := pieceStart i
  2 * X / ((X - 3) * (X - 4))

private def RootChecks (x : ℚ) : Prop :=
  0 < x ∧ x ≤ 1/1000 ∧ 0 < eps x ∧ eps x < 1 ∧
  0 ≤ sqrtHi (1 + x) ∧ 1 + x ≤ sqrtHi (1 + x) ^ 2 ∧
  0 ≤ sqrtHi (1 + 4*x/(1-4*x)^2) ∧
    1 + 4*x/(1-4*x)^2 ≤ sqrtHi (1 + 4*x/(1-4*x)^2) ^ 2 ∧
  0 < sqrtLo (1 - eps x) ∧ sqrtLo (1 - eps x) ^ 2 ≤ 1 - eps x

private instance (x : ℚ) : Decidable (RootChecks x) := by unfold RootChecks; infer_instance

private theorem rootChecks : ∀ i : Fin 33, RootChecks (q i) := by decide +kernel

private theorem gates : ∀ i : Fin 33,
    0 < r i ∧ 4 < pieceStart i ∧ 2 ^ allpLog2 i ≤ pieceStart i ∧
    585 < ((count i : ℚ) + 1) * logLower (pieceStart i) (allpLog2 i) ∧
    (count i : ℚ) * density i < 1 ∧ upperG i < 2 ∧
    upperG i / (1 - (count i : ℚ) * density i) ≤ (allpRecord i).kD := by
  decide +kernel

private theorem upperEo_sound (x t : ℚ) (hx : RootChecks x) (ht : 0 ≤ t) :
    eo x t ≤ (upperEo x t : ℝ) := by
  obtain ⟨hx0, hx1, he0, he1, hu, hu2, hv, hv2, hw, hw2⟩ := hx
  let u := sqrtHi (1 + x)
  let v := sqrtHi (1 + 4*x/(1-4*x)^2)
  let w := sqrtLo (1 - eps x)
  have hcaste : (eps x : ℝ) = eZero x := by unfold eps eZero; push_cast; rfl
  have hxpos : 0 < (x : ℝ) := by exact_mod_cast hx0
  have hxs := (Rat.cast_le (K := ℝ)).mpr hx1
  push_cast at hxs
  have ht0 : 0 ≤ (t : ℝ) := by exact_mod_cast ht
  have hepos : 0 < eZero x := hcaste ▸ (by exact_mod_cast he0 : (0 : ℝ) < eps x)
  have hed : 0 < 1 - eZero x := by
    rw [← hcaste]; exact sub_pos.mpr (by exact_mod_cast he1)
  have hden : 0 < 1 - (x : ℝ) := by linarith
  have hu' : Real.sqrt (1 + (x : ℝ)) ≤ (u : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by exact_mod_cast hu, by exact_mod_cast hu2⟩
  have hv' : Real.sqrt (1 + 4*(x : ℝ)/(1-4*(x : ℝ))^2) ≤ (v : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by exact_mod_cast hv, by exact_mod_cast hv2⟩
  have hwpos : 0 < (w : ℝ) := by exact_mod_cast hw
  have hw' : (w : ℝ) ≤ Real.sqrt (1 - eZero x) := by
    apply (Real.le_sqrt hwpos.le hed.le).mpr
    rw [← hcaste]; exact_mod_cast hw2
  have hg : gammaAS x t (Real.sqrt (1+x)) (Real.sqrt (1+4*x/(1-4*x)^2)) ≤
      gammaAS x t u v := by
    unfold gammaAS
    gcongr
  have hcol : cColS x t (Real.sqrt (1-eZero x)) ≤ cColS x t w := by
    unfold cColS
    gcongr
  have hro : ∀ {a b c d : ℝ}, a ≤ b → c ≤ d → roS x t a c ≤ roS x t b d := by
    intro a b c d hab hcd
    unfold roS
    gcongr
  have hframe := hro hg hcol
  have h14 : 0 ≤ 14 / (1 - 14 * (x : ℝ)) := by
    have : 0 < 1 - 14 * (x : ℝ) := by linarith
    positivity
  have hEO : eo x t ≤ eoS x t (gammaAS x t u v) (cColS x t w) := by
    unfold eo eoS
    gcongr
  apply hEO.trans_eq
  unfold upperEo eoS roS remainder gammaAS gamma collision cColS eZero
  push_cast
  simp only [hcaste, eZero, u, v, w]

private theorem coefficient_le (i : Fin 33) : coefficient i ≤ (upperG i : ℝ) := by
  have h := upperEo_sound _ _ (rootChecks i) (gates i).1.le
  unfold coefficient upperG
  push_cast
  gcongr
  exact_mod_cast (gates i).1.le

/-- The four block gates of the reference fold certificate at each piece
start, using the larger published budget of 585. -/
theorem blockGates (i : Fin 33) :
    0 ≤ coefficient i ∧ (count i : ℝ) * SignedEstimates.e0 (pieceStart i) < 1 ∧
    585 < ((count i : ℝ) + 1) * Real.log (pieceStart i) ∧
    coefficient i * (Real.sqrt (pieceStart i : ℝ))⁻¹ < 1 ∧
    coefficient i / (1 - count i * SignedEstimates.e0 (pieceStart i)) ≤
      (allpInputs i).k .D := by
  obtain ⟨hr, hX, hk, hlog, hdens, hg2, hcap⟩ := gates i
  obtain ⟨hq, hq1, _⟩ := rootChecks i
  have hr' : 0 ≤ (r i : ℝ) := by exact_mod_cast hr.le
  have hq1' := (Rat.cast_le (K := ℝ)).mpr hq1
  push_cast at hq1'
  have heo := eo_ge (by exact_mod_cast hq : 0 < (q i : ℝ))
    hq1' hr'
  have hg : 0 ≤ coefficient i := by unfold coefficient; nlinarith
  have heq : (density i : ℝ) = SignedEstimates.e0 (pieceStart i) := by
    unfold density SignedEstimates.e0; push_cast; rfl
  have hde : (count i : ℝ) * SignedEstimates.e0 (pieceStart i) < 1 := by
    rw [← heq]; exact_mod_cast hdens
  have hX' : (4 : ℝ) < pieceStart i := by exact_mod_cast hX
  have hgt : coefficient i < 2 := (coefficient_le i).trans_lt (by exact_mod_cast hg2)
  refine ⟨hg, hde, ?_, ?_, ?_⟩
  · have hlog' : (585 : ℝ) < ((count i : ℝ) + 1) *
        ((logLower (pieceStart i) (allpLog2 i) : ℚ) : ℝ) := by exact_mod_cast hlog
    exact hlog'.trans_le (mul_le_mul_of_nonneg_left (logLower_le hk) (by positivity))
  · rw [← div_eq_mul_inv, div_lt_one (Real.sqrt_pos.mpr (by linarith))]
    exact hgt.trans (by apply (Real.lt_sqrt (by norm_num)).mpr; linarith)
  · change _ ≤ ((allpRecord i).kD : ℝ)
    refine (div_le_div_of_nonneg_right (coefficient_le i) (by linarith)).trans ?_
    rw [← heq]; exact_mod_cast hcap

/-- Only the physical F21 lower form estimate is required on the primes of
the piece. Its coefficient, count and block inflation have been fixed. -/
def PrimeEstimate (i : Fin 33) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p % 4 = 3 → pieceStart i ≤ p → p < pieceStop i →
    FoldCutCap (coefficient i) p

theorem middleFoldCut {i : Fin 33} (h : PrimeEstimate i) : MiddleFoldCut i := by
  obtain ⟨hg, hd, hlog, hsq, hcap⟩ := blockGates i
  exact ⟨coefficient i, count i, hg, hd, lt_trans (by norm_num) hlog, hsq, hcap, h⟩

end Sarkozy.RecordInduction.VerifiedFold
