module

public import Supplement.FourCycleElementary
public import Supplement.PhysicalUpperLineOldCovariance

/-! Four centered prime-change forms on two physical representatives suffice
for all eight dense LR/RL record prices. The old forms, operator radii and
tensor gates are consequences of the literature inputs and the price table. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.DenseRecords

open Finset Sarkozy.HsumProof Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.UpperComparison
open Sarkozy.RecordInduction.UpperRepair Sarkozy.BlockSpecPaper Sarkozy.ComparisonLawPaper
open Sarkozy.CancellationSteps Sarkozy.MainTarget Sarkozy.BlockAnchor Sarkozy.FirstStagePaper
open Sarkozy.F7Repair Sarkozy.BlockAdapter Sarkozy.SpectralC Sarkozy.Recentering Sarkozy.Extraction EmittedTensor

private def shareQ (k : Fin 310) (s skew : Bool) : ℚ :=
  (if skew then (UpperPrice.stateCap k (LineSwap.state s)).2 else (UpperPrice.stateCap k (LineSwap.state s)).1) /
    (if s then 2 else 6)

private theorem shareQ_cast (k : Fin 310) (s skew : Bool) :
    (shareQ k s skew : ℝ) = perRecord k (LineSwap.state s) skew := by
  have card : ∀ s : Bool, (changedOf (LineSwap.state s)).card = if s then 2 else 6 := by decide +kernel
  cases s <;> cases skew <;> simp [shareQ,perRecord,card]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem shareQ_bounds : ∀ (k : Fin 310) (s a : Bool), 1 ≤ shareQ k s a ∧ shareQ k s a ≤ 2 := by
  decide +kernel

theorem price_range (b : UpperPrice.UpperBlock) (s a : Bool) :
    BlockSpecPaper.blockScale b.2.val ≤ price b s a ∧ price b s a ≤ 2*BlockSpecPaper.blockScale b.2.val := by
  have share := shareQ_bounds b.1 s a
  have hr : (1:ℝ) ≤ (shareQ b.1 s a : ℝ) ∧ (shareQ b.1 s a : ℝ) ≤ 2 := by exact_mod_cast share
  rw [shareQ_cast] at hr
  have pos := (blockScale_pos b.2.val).le
  exact ⟨by simpa only [one_mul] using mul_le_mul_of_nonneg_right hr.1 pos, mul_le_mul_of_nonneg_right hr.2 pos⟩

/-- Centered radius of the emitted old coupling on either line orientation. -/
noncomputable abbrev oldBlockRadius (b : UpperPrice.UpperBlock) := (223/50:ℝ)*BlockSpecPaper.blockScale b.2.val

private theorem prime_scale (b : UpperPrice.UpperBlock) (i) : rp (primes b.2.val i) ≤ BlockSpecPaper.blockScale b.2.val := by
  rw [BlockSpecPaper.blockScale,rpow_neg_half_eq]
  exact inv_le_inv₀ (Real.sqrt_pos.mpr (by exact_mod_cast (Fact.out : (primes b.2.val i).Prime).pos))
    (Real.sqrt_pos.mpr (blockLeast_pos _)) |>.mpr (Real.sqrt_le_sqrt (by exact_mod_cast blockLeast_le b.2.val i))

variable {w : Target.Weil} {A : LocalInputs}

/-- Both old record orientations obey the common radius with the least
block prime in the denominator. -/
theorem old_forms (b : UpperPrice.UpperBlock) (s : Bool) :
    oldAt (w:=w) (A:=A) b s (oldBlockRadius b) := by
  have rl : oldAt (w:=w) (A:=A) b true (oldBlockRadius b) := by
    intro i f g hf hg
    have hp := prime_ge_P3 b i
    have h47 := (show 2^47 ≤ P3 by decide +kernel).trans hp
    have h4 := DLK.fourCycleBound DLK.Incidence.fourCycle (p:=primes b.2.val i) (by omega)
    have u := rl_centered (primes b.2.val) (upperNe w (upperConfig A b)) i h47 (blockPrimes_mod_ge _ i).1
      (primeWeil w b i) h4 f g hf hg
    exact u.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (prime_scale b i)
      (by norm_num : (0:ℝ) ≤ 223/50)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  cases s
  · exact oldTest_flip _ _ (s:=true) rl
  · exact rl

/-- The old and corrected radii fit both tensor prices at every selected
block, since all per-record prices are between once and twice its scale. -/
theorem oldRadius_gates (b : UpperPrice.UpperBlock) (s : Bool) :
    let r := oldBlockRadius b
    0 ≤ r ∧ r + price b s false + price b s true ≤ 1 ∧
    ∀ a, (r + price b s false + price b s true)^2 + r^2 ≤ price b s a := by
  let x := BlockSpecPaper.blockScale b.2.val
  have xp : 0 ≤ x := (blockScale_pos _).le
  have lower : (10000:ℝ) ≤ blockLeast b.2.val := by
    exact_mod_cast (show (10000:ℕ) ≤ 2^24 by decide).trans (two_pow_24_le_blockLeast b.2.val)
  have scaleSq := mul_le_mul_of_nonneg_left lower (sq_nonneg x)
  change x^2 * 10000 ≤ BlockSpecPaper.blockScale b.2.val ^ 2 * blockLeast b.2.val at scaleSq
  rw [blockScale_sq_mul] at scaleSq
  have small : x ≤ 1/100 := by nlinarith only [scaleSq]
  have ps := price_range b s false
  have pa := price_range b s true
  have rs : 0 ≤ oldBlockRadius b := mul_nonneg (by norm_num) xp
  have sum0 := add_nonneg (add_nonneg rs (xp.trans ps.1)) (xp.trans pa.1)
  have sum : oldBlockRadius b + price b s false + price b s true ≤ (223/50+4)*x := by
    change 223/50*x+_+_ ≤ _
    linarith only [ps.2,pa.2]
  refine ⟨rs,?_,?_⟩
  · linarith only [sum,small]
  · intro a
    apply le_trans _ (price_range b s a).1
    have sq := pow_le_pow_left₀ sum0 sum 2
    change (oldBlockRadius b+_+_)^2 + (223/50*x)^2 ≤ x
    nlinarith only [sq,mul_le_mul_of_nonneg_right small xp,sq_nonneg x]

variable (D : Corrections w A)

/-- Each physical upper block requires the symmetric and skew singleton
changes for its band-selected LR mixture and its RL mixture. Both signs
are tested on the same prime law and the old marginal. -/
def CorrectedForms : Prop :=
  ∀ b s, SingleChanges (representative s) (primes b.2.val) (upperNe w (upperConfig A b))
    (primeLaw D b s (representative s) (representative_changed s)) (price b s)

/-- Exact reduction of the eight per-record signed-prime certificates to
the four corrected forms. The four-cycle estimate is proved in Lean. -/
theorem corrected_iff_signed : CorrectedForms D ↔ SignedPrimePrices D := by
  rw [←representative_signed_iff]
  constructor
  · intro h b s
    obtain ⟨pos,r1,gate⟩ := oldRadius_gates b s
    exact ⟨⟨oldBlockRadius b,pos,r1,gate,old_forms (w:=w) (A:=A) b s,h b s⟩⟩
  · intro h b s
    obtain ⟨v⟩ := h b s
    exact v.single

theorem CorrectedForms.block {D : Corrections w A} (h : CorrectedForms D) : Prices D :=
  ((corrected_iff_signed D).mp h).prime.block

end Sarkozy.RecordInduction.Selected.Repair.DenseRecords
