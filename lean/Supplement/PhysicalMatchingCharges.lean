module

public import Sarkozy.HsumProof.PaperKappa
public import Supplement.PhysicalMiddlePrices
public import Supplement.SelectedStageRepricing
public import Supplement.SelectedStageScalar

/-! The price of the two matching changes, the deletions, merges and constants,
and the two signed fold sides on the selected middle pieces. The last pair
retains the reciprocal of the full middle mass. The piece-start inverse
radius bounds the fourth and fifth powers by the cubic charge. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Finset Sarkozy.PartV Sarkozy.MiddleRecords Sarkozy.PartVLaws Sarkozy.BlockSpecPaper
  Sarkozy.CancellationSteps Sarkozy.PaperNumbers Sarkozy.MainTarget
open CompletionData StagePrice

def radius (i : Fin 33) : ℚ := 1 / ((pieceStart i).sqrt : ℚ)
/-- The symmetric matching price uses the proved single-prime bound of
§21. Its larger coefficient fits the matching budget. -/
noncomputable def matchingPrices (i : Fin 33) : MainFinal.MiddleConsts :=
  { prices i with sE := (HsumProof.kSE i:ℝ) }

def matchTwo (i : Fin 33) : ℚ :=
  2*(record i).wD*(HsumProof.kSE i + value (rows i).matchSkew)
def matchThree (i : Fin 33) : ℚ :=
  let W := record i
  let q := 1 / (pieceStart i : ℚ)
  let r := radius i
  let sym := 20/((1-2*q)*(1-3*q)) + 4/(1-2*q) + 2/(1-q)
  let skew := 4*(1+8*r)/((1-2*q)*(1-3*q)) + 2/(1-q)
  6*W.vR + 2*W.vD*(W.f₁+W.h₁) + W.wR*skew +
    (2*W.vC + W.wR*sym + 2*W.wC/(1-q))*r + (2*W.wC/(1-q)^2)*r^2
def foldTwo (i : Fin 33) : ℚ :=
  2*((record i).wD*value (rows i).side - (record i).vD)

private def term (i : Fin 33) : ℚ :=
  reprice*(matchTwo i*cap2 i + matchThree i*cap3 i + foldTwo i*StagePrice.normalize i*cap2 i)
private def roundedTerm (i : Fin 33) : ℚ := (⌈10^36*term i⌉₊ : ℚ)/10^36

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
private theorem signs : ∀ i : Fin 33, 0 ≤ matchTwo i ∧ 0 ≤ matchThree i ∧ 0 ≤ foldTwo i := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 7000000 in
private theorem rounded_sum : ∑ i, roundedTerm i ≤ 598877 / 1000000 := by decide +kernel

/-- A block price majorant with separate unnormalized replacement costs and
normalized fold sides. All coefficients depend only on the recorded piece. -/
def MatchingBlockBound (f : Blk → ℝ) : Prop :=
  ∀ b i, blockSite b = .inl i →
    f b ≤ ((matchTwo i:ℝ)*BlockSpecPaper.blockScale b^2 +
      (matchThree i:ℝ)*BlockSpecPaper.blockScale b^3)*UpperPrice.selection b +
      (foldTwo i:ℝ)*BlockSpecPaper.blockScale b^2*(StageCharges.normalizer b*UpperPrice.selection b)

private theorem raw_charge_le (i : Fin 33) (d : ℕ) :
    base decay d i ≤ (reprice:ℝ)*base (anchor:ℝ) d i := by
  unfold base blockCharge
  rw [mul_sum]
  apply sum_le_sum
  intro b hb
  have h := select_le b i (mem_filter.mp hb).2 reprice_le
  exact (mul_le_mul_of_nonneg_left h (pow_nonneg (blockScale_pos b).le d)).trans_eq (by ring)

private theorem piece_total_le (H : AnchorCharges) (i : Fin 33) :
    ((matchTwo i:ℝ)*base decay 2 i + (matchThree i:ℝ)*base decay 3 i) +
      (foldTwo i:ℝ)*StageCharges.charge 2 i ≤ (term i:ℝ) := by
  have hR : 0 ≤ (reprice:ℝ) := by norm_num [reprice]
  have hN : 0 ≤ (StagePrice.normalize i:ℝ) := by exact_mod_cast (pieceChecks i).2.2.2.2.1
  obtain ⟨ha,hb,hc⟩ := signs i
  have h2 := (raw_charge_le i 2).trans (mul_le_mul_of_nonneg_left (H.two i) hR)
  have h3 := (raw_charge_le i 3).trans (mul_le_mul_of_nonneg_left (H.three i) hR)
  have hf := (charge_bound 2 i reprice_le).trans
    (mul_le_mul_of_nonneg_left (H.two i) (mul_nonneg hN hR))
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h2 (by exact_mod_cast ha))
    (mul_le_mul_of_nonneg_left h3 (by exact_mod_cast hb)))
    (mul_le_mul_of_nonneg_left hf (by exact_mod_cast hc))).trans_eq
  unfold term
  push_cast
  ring

/-- Reprice the replacement and fold sides at the published decay, aggregate
the two anchor histograms and compare the exact rational sum to the budget. -/
theorem matching_middle_le (H : AnchorCharges) {f : Blk → ℝ} (h : MatchingBlockBound f) :
    middleBlockSum f ≤ 598877/1000000 := by
  let α := fun i : Fin 33 => (matchTwo i : ℝ)
  let β := fun i : Fin 33 => (matchThree i : ℝ)
  let γ := fun i : Fin 33 => (foldTwo i : ℝ)
  let sel := UpperPrice.selection
  let weighted := fun b : Blk => StageCharges.normalizer b * sel b
  calc middleBlockSum f ≤ ∑ b, (siteLin α β b (sel b) (blockSite b) +
                              siteLin γ 0 b (weighted b) (blockSite b)) := by
         rw [middleBlockSum, sum_filter]
         apply sum_le_sum
         intro b _
         rcases hs : blockSite b with i | j
         · simpa [siteLin, α, β, γ, sel, weighted] using h b i hs
         · simp [siteLin]
       _ = ∑ i, ((matchTwo i:ℝ)*base decay 2 i + (matchThree i:ℝ)*base decay 3 i +
                    (foldTwo i:ℝ)*StageCharges.charge 2 i) := by
         rw [sum_add_distrib, sum_siteLin, sum_siteLin, ← sum_add_distrib]
         apply sum_congr rfl
         intro i _
         simp only [Pi.zero_apply, zero_mul, add_zero]
         rfl
       _ ≤ ∑ i, (term i:ℝ) := sum_le_sum fun i _ => piece_total_le H i
       _ ≤ ∑ i, (roundedTerm i:ℝ) := by
         apply sum_le_sum
         intro i _
         have : term i ≤ roundedTerm i := by
           apply (le_div_iff₀ (by norm_num : (0:ℚ) < 10^36)).mpr
           simpa [mul_comm] using Nat.le_ceil (10^36*term i)
         exact_mod_cast this
       _ ≤ _ := by
         have hq : (↑(∑ i, roundedTerm i) : ℝ) ≤ (↑(598877 / 1000000 : ℚ) : ℝ) :=
           Rat.cast_le.mpr rounded_sum
         simpa using hq

theorem matching_budget (H : AnchorCharges) {f : Blk → ℝ} (h : MatchingBlockBound f) :
    (12/2^70 + middleBlockSum f) + (MainFinalF1c.tailStTC + MainFinalF1c.tailAtTC) ≤
      ((LedgerInputs.limits .matching).hi:ℝ) := by
  rw [MainFinalF1c.tailTC_eq]
  apply (add_le_add (add_le_add le_rfl (matching_middle_le H h)) le_rfl).trans
  change (12/2^70 + 598877/1000000 : ℝ) + 3/2^151 ≤ ((LedgerInputs.limits .matching).hi:ℝ)
  have hq := Rat.cast_le (K := ℝ) |>.mpr (show (12/2^70 + 598877/1000000 : ℚ) + 3/2^151 ≤
    (LedgerInputs.limits .matching).hi by decide +kernel)
  simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using hq

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
