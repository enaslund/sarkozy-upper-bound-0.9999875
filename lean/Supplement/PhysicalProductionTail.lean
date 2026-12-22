module

public import Supplement.PhysicalProductionTailPacket
public import Supplement.RepairSummability
public import Sarkozy.BracketEnergy.Bracket

/-! The physical tail packet in the matching and wrapping products of the selected family. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Sarkozy.PartV Sarkozy.TheoremC Sarkozy.TheoremCBlock Sarkozy.BlockFrame
  Sarkozy.BlockAnchor Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.CancellationSteps
  Sarkozy.BlockSpecPaper Sarkozy.GramBracketPaper Sarkozy.FirstStagePaper
  Sarkozy.PartVLaws Sarkozy.RecordExpansion Sarkozy.ComparisonLawPaper
  Sarkozy.EnvelopesPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production
open Sarkozy.TheoremCBlock.Structured (wrapInc envIncL envIncR)
open Sarkozy.Structured (variationLaw totalVariation)

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "D" => PhysicalRecords.toData (withAtomPrices (physical H (summability H)) (atomPrices H (summability H)))

theorem wrapInc_tail_eq (L : ℕ) (j : PaperJt L) :
    wrapInc D L (.inr j) = tailIncrement hW (P4_le_paperTail j) := rfl

attribute [local irreducible] kept otherAtoms

/-- Both matching increments are the original CP4 packet at each unrefined tail prime. -/
theorem matching_tail_eq (L : ℕ) (j : PaperJt L) :
    envIncL D L (.inr j) = wrapInc D L (.inr j) ∧ envIncR D L (.inr j) = wrapInc D L (.inr j) := by
  let R := onOthers (prefixOnly G)
  have hkL (i : R.IK L (.inr j)) : R.kL L (.inr j) i = 0 := by
    simp only [R,onOthers,prefixOnly,EnvelopeRefinement.restrictAtoms,Sum.isLeft_inr,
      Bool.false_eq_true,↓reduceIte,ite_self]
  have hkR (i : R.IK L (.inr j)) : R.kR L (.inr j) i = 0 := by
    simp only [R,onOthers,prefixOnly,EnvelopeRefinement.restrictAtoms,Sum.isLeft_inr,
      Bool.false_eq_true,↓reduceIte,ite_self]
  have hrepl : R.repl L (.inr j) = ∅ := by
    simp only [R,onOthers,prefixOnly,EnvelopeRefinement.restrictAtoms,Sum.isLeft_inr,
      Bool.false_eq_true,↓reduceIte,ite_self]
  have he : R.extra L (.inr j) = wrapInc D L (.inr j) := by
    unfold EnvelopeRefinement.extra wrapInc
    refine sum_congr rfl fun t _ => ?_
    simp only [EnvelopeRefinement.normCoef,hrepl,notMem_empty,↓reduceIte,sum_changeType]
    rfl
  constructor
  · change (∑ i, R.coefL L (.inr j) i • R.recd L (.inr j) i) = _
    rw [R.sum_coefL_smul]
    simp only [hkL,zero_smul,sum_const_zero,zero_add,he]
  · change (∑ i, R.coefR L (.inr j) i • R.recd L (.inr j) i) = _
    rw [R.sum_coefR_smul]
    simp only [hkR,zero_smul,sum_const_zero,zero_add,he]

/-- The wrapping and the left and right matching increments all satisfy the
unit moment on every tail prime at the selected density exponent. -/
theorem production_tail_moments (L : ℕ) (j : PaperJt L) :
    ∀ K : SlotMeasure (ZMod (paperTail L j)),
      K = wrapInc D L (.inr j) ∨ K = envIncL D L (.inr j) ∨ K = envIncR D L (.inr j) →
      ∀ hK : 0 < totalVariation (lawDensity K),
        MixedLpBound (variationLaw _ hK) (72 / params.densityExponent) 1 := by
  classical
  rw [(matching_tail_eq H L j).1,(matching_tail_eq H L j).2,wrapInc_tail_eq H L j]
  simp only [or_self]
  rintro _ rfl hK
  exact (tail_increment_moment hW (P4_le_paperTail j) hK).mono_exponent zero_le_one
    (by norm_num) (by norm_num [params])

end Sarkozy.RecordInduction.Selected.Repair
