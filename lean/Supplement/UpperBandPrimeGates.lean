module

public import PrimeCertificates.UpperBands

/-! Outward block inflation for each selected chamber, layer and observed cut.
The exponential majorant uses the checked lower logarithm of the actual band
start and the log budget of that same record. -/

@[expose] public section

namespace Sarkozy.RecordInduction.UpperPrime

open Sarkozy.PartV Sarkozy.UpperRecords Sarkozy.UpperCapsPaper

noncomputable def rad (k : Fin 310) (c : Cut) : ℚ :=
  (params k c).B * (CompletionData.record k).budget / ((bandOf k).1 * lamQ k)

def Gate (k : Fin 310) (c : Cut) : Prop :=
  let a := params k c
  let y := rad k c
  0 ≤ a.g ∧ 0 ≤ a.B ∧ 1 < (bandOf k).1 ∧ a.g^2 < (bandOf k).1 ∧
    0 < lamQ k ∧ y ≤ 1 ∧ a.g * (1+y+y^2/2+2/9*y^3) ≤ cap k c

noncomputable instance (k : Fin 310) (c : Cut) : Decidable (Gate k c) := by unfold Gate; infer_instance

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
theorem gates (c : Cut) : ∀ k : Fin 310, Gate k c := by
  cases c with
  | root => decide +kernel
  | layer => decide +kernel
  | common d => cases d <;> decide +kernel

/-- The conditions that tensorize the per-prime lower and upper quadratic
forms at the published block cap. -/
theorem inflation (k : Fin 310) (c : Cut) :
    let a := params k c
    let X : ℝ := (bandOf k).1
    0 ≤ (a.g : ℝ) ∧ 0 ≤ (a.B : ℝ) ∧ 1 < X ∧ (a.g : ℝ) * (√X)⁻¹ < 1 ∧
      (a.g : ℝ) * Real.exp ((a.B : ℝ) * (CompletionData.record k).budget /
        (X * Real.log X)) ≤ (cap k c : ℝ) := by
  obtain ⟨hg,hB,hX,hsq,hl,hy,hcap⟩ := gates c k
  have hg' : 0 ≤ ((params k c).g : ℝ) := by exact_mod_cast hg
  have hB' : 0 ≤ ((params k c).B : ℝ) := by exact_mod_cast hB
  have hX' : (1 : ℝ) < (bandOf k).1 := by exact_mod_cast hX
  refine ⟨hg', hB', hX', mul_inv_sqrt_lt_one hg' (by linarith) (by exact_mod_cast hsq), ?_⟩
  apply UpperReference.Cert.inflation_le hg' hB' (Nat.cast_nonneg _)
    (lt_trans zero_lt_one hX') (by exact_mod_cast hl) (log_band_ge k)
  · unfold rad at hy
    exact_mod_cast hy
  · have h : (((params k c).g * (1 + rad k c + (rad k c)^2 / 2 +
          2/9 * (rad k c)^3) : ℚ) : ℝ) ≤ (cap k c : ℝ) := by exact_mod_cast hcap
    unfold rad at h
    push_cast at h
    exact h

end Sarkozy.RecordInduction.UpperPrime
