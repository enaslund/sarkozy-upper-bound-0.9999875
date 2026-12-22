module

public import Supplement.PhysicalCliqueSixAtom
public import Supplement.PhysicalUpperRecordsMatching
public import Supplement.PhysicalEnvelopeIdentificationTailAtom

/-! Select the twelve-query physical one-way tail repair for the published decay and bound its
weighted and unweighted record prices. Use the square-clique deletion on the
clique atoms. Only the upper and middle blocks remain as data. -/

@[expose] public section

open Finset

namespace Sarkozy.RecordInduction.Selected.Repair

open Sarkozy.PartV Sarkozy.PartVRecords Sarkozy.PartVLaws Sarkozy.CancellationSteps
  Sarkozy.BlockSpecPaper Sarkozy.FirstStagePaper Sarkozy.GramBracketPaper Sarkozy.BlockAnchor
  Sarkozy.MainTarget Sarkozy.MainAnchor Sarkozy.TheoremC Sarkozy.TheoremCBlock
  Sarkozy.UpperComparison Sarkozy.RecordExpansion Sarkozy.ComparisonLawPaper Sarkozy.BlockFrame
  Sarkozy.EnvelopesPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.HsumProof
open Sarkozy.TailPrices (sum_le_tail sum_le_tail_weighted rpow_quarter P4_pos)
open Sarkozy.MainFinalF1c (kSTC kATC kSTC_nonneg kATC_nonneg tailStTC tailAtTC paperTail_injOn)

variable (hW : Target.Weil) (hMR : Target.MovingRoot) (hFour : Target.FourCycle) (A : LocalInputs)

theorem tail_reference (q : ℕ) [Fact q.Prime] (h : P4 ≤ q) :
    (prefixReference hW hMR hFour A).μp q = tailLaw q (tailNe hW h) := by
  change tailFamilyFrom P4 q = _
  unfold tailFamilyFrom
  rw [dite_eq_left (⟨Fact.out, h⟩ : q.Prime ∧ P4 ≤ q), dite_eq_left (tailNe hW h)]

noncomputable def physicalTailAtom (q : ℕ) [Fact q.Prime] (h : P4 ≤ q) :
    TailAtomInputs q (tailNe hW h) (signedIntegral ((prefixReference hW hMR hFour A).μp q).weight) :=
  TailIdentification.tailAtomFor hW h _
    (congrArg (fun μ => signedIntegral (FiniteLaw.weight μ)) (tail_reference hW hMR hFour A q h))

/-- The comparison chosen in the published conditional theorem uses the
corrected law of the twelve-query schedule at every tail prime. -/
theorem physicalTailAtom_law (q : ℕ) [Fact q.Prime] (h : P4 ≤ q) :
    (physicalTailAtom hW hMR hFour A q h).ν = TailIdentification.correctedTwelveLaw hW h := rfl

variable {hW hMR hFour A}

theorem tail_sym (q : ℕ) [Fact q.Prime] (h : P4 ≤ q) :
    (physicalTailAtom hW hMR hFour A q h).toAtom.sprice ((q : ℝ) ^ (2*decay)) ≤
      kSTC * (q : ℝ) ^ (-((1/2 - 2*decay)+1)) :=
  TailIdentification.tailAtom_sym_price hW h decay

theorem tail_skew (q : ℕ) [Fact q.Prime] (h : P4 ≤ q) :
    (physicalTailAtom hW hMR hFour A q h).toAtom.aprice ((q : ℝ) ^ (2*decay)) ≤
      kATC * (q : ℝ) ^ (-((1/2 - 2*decay)+1)) :=
  TailIdentification.tailAtom_skew_price hW h decay

variable (hW hMR hFour A)

/-- The square-clique comparison law on the selected prefix is the deletion of
the exceptional query event from the reference law. -/
noncomputable def physicalCliqueAtom (q : PrefixCoord) : PrefixAtom hW hMR hFour A (.inl q) :=
  ((CliqueDeletion.paperCliqueDeletion blockMap hW (spec A hW)
    (TailCorrCore.tailInputsCorr hW hMR hFour) q).toAtom
      ((prefixReference hW hMR hFour A).unif₀ (.inl q))).congrLam
        (paperLam_inl hW (spec A hW) (TailCorrCore.tailInputsCorr hW hMR hFour) firstInputs q).symm

/-- Choose the six-query comparison or the earlier reflection-closed comparison. -/
noncomputable def chosenCliqueAtom (six : Bool) (q : PrefixCoord) : PrefixAtom hW hMR hFour A (.inl q) :=
  (PaperClique.chosen blockMap q six).congrLam
    (paperLam_inl hW (spec A hW) (TailCorrCore.tailInputsCorr hW hMR hFour) firstInputs q).symm

/-- The upper and middle block records on the finite prefix of the comparison. -/
structure PrefixFamily where
  sixQueries : Bool := false
  upper : ∀ b, UpperLayer hW A b
  ledger : ∀ b t, (∑ j ∈ changedOf t, (upper b).cs j) ≤ ((UpperPrice.stateCap b.1 t).1 : ℝ) ∧
    (∑ j ∈ changedOf t, (upper b).ca j) ≤ ((UpperPrice.stateCap b.1 t).2 : ℝ)
  middle : ∀ b : Blk, ∀ i : Fin 33, blockSite b = .inl i → PrefixAtom hW hMR hFour A (.inr b)

variable {hW hMR hFour A} (I : PrefixFamily hW hMR hFour A)

theorem decay_le_tail : decay ≤ 1 / 1024 := by norm_num [decay]

/-- Complete the comparison using the proved tail prices and the same accepted reference law. -/
noncomputable def PrefixFamily.toFamily (I : PrefixFamily hW hMR hFour A) : Family hW hMR hFour A where
  upper := I.upper
  ledger := I.ledger
  clique := chosenCliqueAtom hW hMR hFour A I.sixQueries
  middle := I.middle
  tail := physicalTailAtom hW hMR hFour A
  St := tailStTC
  At := tailAtTC
  tailS L := sum_le_tail univ (paperTail L) (paperTail_injOn L) (fun j _ => P4_le_paperTail j)
    (by norm_num [decay] : 0 ≤ decay) decay_le_tail kSTC_nonneg _ (fun j _ => tail_sym _ (P4_le_paperTail j))
  tailA L := sum_le_tail univ (paperTail L) (paperTail_injOn L) (fun j _ => P4_le_paperTail j)
    (by norm_num [decay] : 0 ≤ decay) decay_le_tail kATC_nonneg _ (fun j _ => tail_skew _ (P4_le_paperTail j))

theorem PrefixFamily.weighted_tail (L : ℕ) :
    ∑ j : PaperJt L, oneWeight (paperAtomMap blockMap) paperTail paperPP paperEP L (.inr j) ^ (1/4 : ℝ) *
      (symTotal (I.toFamily.comparison.π L) (.inr j) + skewTotal (I.toFamily.comparison.π L) (.inr j))
      ≤ (kSTC+kATC)/2^124 := by
  let s (j : PaperJt L) := (physicalTailAtom hW hMR hFour A (paperTail L j)
      (P4_le_paperTail j)).toAtom.sprice ((paperTail L j : ℝ) ^ (2*decay))
  let t (j : PaperJt L) := (physicalTailAtom hW hMR hFour A (paperTail L j)
      (P4_le_paperTail j)).toAtom.aprice ((paperTail L j : ℝ) ^ (2*decay))
  change ∑ j, (paperTail L j : ℝ) ^ (1/4 : ℝ) * (s j + t j) ≤ _
  refine sum_le_tail_weighted univ (paperTail L) (paperTail_injOn L) (fun j _ => P4_le_paperTail j)
    (by norm_num [decay] : 0 ≤ decay) decay_le_tail (add_nonneg kSTC_nonneg kATC_nonneg) _ (fun j _ => ?_)
  have hq0 := lt_of_lt_of_le P4_pos (P4_le_paperTail j)
  have hw : 0 ≤ (paperTail L j : ℝ) ^ (1/4 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [mul_comm, ← rpow_quarter hq0 decay, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hw
  rw [add_mul]
  exact add_le_add (tail_sym _ (P4_le_paperTail j)) (tail_skew _ (P4_le_paperTail j))

end Sarkozy.RecordInduction.Selected.Repair
