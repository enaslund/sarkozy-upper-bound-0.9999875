module

public import Supplement.UpperPriceBands
public import Supplement.PhysicalBlocks
public import Sarkozy.MainTarget.Block

/-! The direct finite prices on the paper's physical upper blocks at the final exponent. -/

@[expose] public section

open Finset

namespace Sarkozy.RecordInduction.UpperPrice

open Sarkozy.PartV Sarkozy.UpperComparison Sarkozy.HsumProof Sarkozy.BlockSpecPaper
  Sarkozy.PartVLaws Sarkozy.MainTarget

abbrev Blk := Selected.Blk

noncomputable def blocks (i : Fin 310) : Finset Blk := univ.filter (fun b => blockSite b = .inr i)
noncomputable def selection (b : Blk) : ℝ :=
  paperSelAt (paperAtomMap (paperBlockOf PaperNumbers.paperCell)) decay (.inr b)

theorem block_radius (i : Fin 310) (b : Blk) (hb : b ∈ blocks i) :
    (radiusQ i : ℝ) ≤ BlockSpecPaper.blockScale b := by
  have hs : blockSite b = .inr i := (mem_filter.mp hb).2
  obtain ⟨j, hj⟩ := blockLeast_mem b
  have he := (mem_site j).2
  rw [hj, hs] at he
  have hstop : (UpperScale.base i).stop = (bandOf i).2 :=
    congrArg Prod.snd (UpperRecords.CompletionData.record_endpoints i)
  rw [BlockSpecPaper.blockScale, BlockAdapter.rpow_neg_half_eq]
  apply radius_le i (lt_of_lt_of_le (by decide : 0 < 2^24) (two_pow_24_le_blockLeast b))
  rw [hstop]
  exact he.le

/-- These five analytic inputs per band are the sums of the actual selection
weights times the degree powers, for the recorded paper cell at the published decay. -/
def ChargeBounds : Prop :=
  ∀ i d, d ∈ upperDegrees →
    ∑ b ∈ blocks i, selection b * BlockSpecPaper.blockScale b ^ d ≤ (chargeQ i d : ℝ)

/-- Local physical hypotheses for direct comparison prices. The record data
may differ at every block, while a state's bound comes from its band. -/
structure LocalPrices (s a : Blk → ℝ) : Prop where
  recordBounds : ∀ i b, b ∈ blocks i →
    ∃ (Cs Ca : UpIdx → ℝ) (hs : ∀ j, 0 ≤ Cs j) (ha : ∀ j, 0 ≤ Ca j),
      (∀ t, (∑ j ∈ changedOf t, Cs j) ≤ ((stateCap i t).1 : ℝ) ∧
        (∑ j ∈ changedOf t, Ca j) ≤ ((stateCap i t).2 : ℝ)) ∧
      let L := upperLedger (UpperScale.weights i) Cs Ca hs ha
      s b ≤ (∑ j, L.symCoef (BlockSpecPaper.blockScale b) j) / upPoly (UpperScale.weights i) (BlockSpecPaper.blockScale b) *
        selection b ∧
      a b ≤ (∑ j, L.skewCoef (BlockSpecPaper.blockScale b) j) / upPoly (UpperScale.weights i) (BlockSpecPaper.blockScale b) *
        selection b

noncomputable def upperSum (p : Blk → ℝ) : ℝ := ∑ i : Fin 310, ∑ b ∈ blocks i, p b

theorem direct_prices {s a : Blk → ℝ} (hC : ChargeBounds) (hP : LocalPrices s a) :
    upperSum s < 0.008718625886 ∧ upperSum a < 0.002868387576 := by
  have perBlock (i : Fin 310) (b : Blk) (hb : b ∈ blocks i) :
      s b ≤ polyEval (fun d => ((scaleQ i * symQ i d : ℚ) : ℝ)) (BlockSpecPaper.blockScale b) * selection b ∧
      a b ≤ polyEval (fun d => ((scaleQ i * skewQ i d : ℚ) : ℝ)) (BlockSpecPaper.blockScale b) * selection b := by
    obtain ⟨Cs, Ca, hs, ha, hL, hS, hA⟩ := hP.recordBounds i b hb
    obtain ⟨h₁,h₂⟩ := block_le i Cs Ca hs ha hL (block_radius i b hb)
    have hp : 0 ≤ selection b :=
      zero_le_one.trans (one_le_paperSelAt _ (by norm_num [decay] : 0 ≤ decay) _)
    exact ⟨hS.trans (mul_le_mul_of_nonneg_right h₁ hp), hA.trans (mul_le_mul_of_nonneg_right h₂ hp)⟩
  have perBand (i : Fin 310) (p : Blk → ℝ) (c : Fin 310 → ℕ → ℚ) (bound : ℚ)
      (hc : ∀ d ∈ upperDegrees, 0 ≤ c i d)
      (hp : ∀ b ∈ blocks i, p b ≤ polyEval (fun d => ((scaleQ i * c i d : ℚ) : ℝ))
          (BlockSpecPaper.blockScale b) * selection b)
      (hcap : totalQ c i ≤ bound) : ∑ b ∈ blocks i, p b ≤ (bound : ℝ) := by
    apply (band_sum_le (blocks i) BlockSpecPaper.blockScale selection p _ (fun d => (chargeQ i d : ℝ))
      (fun d hd => by exact_mod_cast mul_nonneg (scale_nonneg i) (hc d hd)) (hC i) hp).trans
    have hcast : (totalQ c i : ℝ) ≤ (bound : ℝ) := by exact_mod_cast hcap
    convert hcast using 1
    unfold totalQ upperDegrees
    push_cast
    rw [mul_sum]
    exact sum_congr rfl fun d _ => by ring
  have hS (i : Fin 310) := perBand i s symQ (symCap i)
    (fun d hd => ((checked i).2.2.2.1 d hd).1) (fun b hb => (perBlock i b hb).1) (checked i).2.2.2.2.1
  have hA (i : Fin 310) := perBand i a skewQ (skewCap i)
    (fun d hd => ((checked i).2.2.2.1 d hd).2) (fun b hb => (perBlock i b hb).2) (checked i).2.2.2.2.2
  have transfer (c : Fin 310 → ℚ) (q : ℚ) (hq : (∑ i, c i) < q) :
      (∑ i, (c i : ℝ)) < (q : ℝ) := by exact_mod_cast hq
  have sLimit := transfer symCap _ caps_sum.1
  have aLimit := transfer skewCap _ caps_sum.2
  norm_num only [Rat.cast_ofScientific] at sLimit aLimit
  exact ⟨(sum_le_sum fun i _ => hS i).trans_lt (sLimit.trans_le (by norm_num)),
    (sum_le_sum fun i _ => hA i).trans_lt (aLimit.trans_le (by norm_num))⟩

/-- An actual block together with its unique upper-site label. -/
abbrev UpperBlock := (i : Fin 310) × {b : Blk // b ∈ blocks i}

theorem upperSum_eq (p : Blk → ℝ) : (∑ b : UpperBlock, p b.2.val) = upperSum p := by
  rw [Fintype.sum_sigma]
  exact sum_congr rfl fun i _ => sum_coe_sort (blocks i) p

/-- Both padded assignments live on the same physical blocks at the published exponent. -/
theorem common_assignments {s a : Blk → ℝ} (hC : ChargeBounds) (hP : LocalPrices s a)
    (hs : ∀ b : UpperBlock, 0 ≤ s b.2.val) (ha : ∀ b : UpperBlock, 0 ≤ a b.2.val)
    (hsPos : 0 < upperSum s) (haPos : 0 < upperSum a) :
    ∃ S A : UpperBlock → ℝ, (∀ b, s b.2.val ≤ S b ∧ a b.2.val ≤ A b) ∧
      ∑ b, S b = MainFinal.finalUpperSym ∧ ∑ b, A b = MainFinal.finalUpperSkew := by
  obtain ⟨h₁, h₂⟩ := direct_prices hC hP
  apply MainFinal.finalUpperAssignments_of_direct _ _ hs ha
  all_goals rw [upperSum_eq]
  exacts [hsPos, haPos, h₁.le, h₂.le]

end Sarkozy.RecordInduction.UpperPrice
