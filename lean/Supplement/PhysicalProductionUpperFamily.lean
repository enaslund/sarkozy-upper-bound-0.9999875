module

public import Supplement.PhysicalProductionUpper
public import Supplement.PhysicalProductionTail

/-! The three selected upper increments in the physical product energies. -/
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

theorem wrapInc_upper_eq (L : ℕ) (b : UpperPrice.UpperBlock) :
    wrapInc D L (upperAtom L b) =
      upperIncrement ((I.upper b).inputs (UpperScale.weights b.1) (blockScale_pos _).le) := by
  let inc (C : PrefixAtom hW hMR hFour A (.inr b.2.val)) :=
    ∑ t : C.T, (C.πt t .sym • C.D t .sym + C.πt t .skew • C.D t .skew)
  change inc (I.toFamily.pre (.inr b.2.val)) = _
  rw [I.toFamily.pre_upper]
  rfl

attribute [local irreducible] kept otherAtoms

theorem matching_upper_eq (L : ℕ) (b : UpperPrice.UpperBlock) :
    envIncL D L (upperAtom L b) = wrapInc D L (upperAtom L b) ∧
    envIncR D L (upperAtom L b) = wrapInc D L (upperAtom L b) := by
  let R := onOthers (prefixOnly G)
  have ho : ¬ kept L (upperAtom L b) := by rw [kept]; exact upper_outside L b
  have hkL (i : R.IK L (upperAtom L b)) : R.kL L (upperAtom L b) i = 0 := by
    simp only [R,onOthers,EnvelopeRefinement.restrictAtoms,ho,↓reduceIte]
  have hkR (i : R.IK L (upperAtom L b)) : R.kR L (upperAtom L b) i = 0 := by
    simp only [R,onOthers,EnvelopeRefinement.restrictAtoms,ho,↓reduceIte]
  have hrepl : R.repl L (upperAtom L b) = ∅ := by
    simp only [R,onOthers,EnvelopeRefinement.restrictAtoms,ho,↓reduceIte]
  have he : R.extra L (upperAtom L b) = wrapInc D L (upperAtom L b) := by
    unfold EnvelopeRefinement.extra wrapInc
    refine sum_congr rfl fun t _ => ?_
    simp only [EnvelopeRefinement.normCoef,hrepl,notMem_empty,↓reduceIte,sum_changeType]
    rfl
  constructor
  · change (∑ i, R.coefL L (upperAtom L b) i • R.recd L (upperAtom L b) i) = _
    rw [R.sum_coefL_smul]
    simp only [hkL,zero_smul,sum_const_zero,zero_add,he]
  · change (∑ i, R.coefR L (upperAtom L b) i • R.recd L (upperAtom L b) i) = _
    rw [R.sum_coefR_smul]
    simp only [hkR,zero_smul,sum_const_zero,zero_add,he]

/-- Matching and wrapping satisfy the selected moment exponent on every actual upper block. -/
theorem production_upper_moments (L : ℕ) (b : UpperPrice.UpperBlock) :
    ∀ K : SlotMeasure (BlockLabel (primes b.2.val)),
      K = wrapInc D L (upperAtom L b) ∨ K = envIncL D L (upperAtom L b) ∨ K = envIncR D L (upperAtom L b) →
      ∀ hK : 0 < totalVariation (lawDensity K),
        MixedLpBound (variationLaw _ hK) (72 / params.densityExponent) 1 := by
  rw [(matching_upper_eq H L b).1,(matching_upper_eq H L b).2,wrapInc_upper_eq H L b]
  simp only [or_self]
  rintro _ rfl hK
  exact (upper_increment_moment b _ hK).mono_exponent zero_le_one (by norm_num) (by norm_num [params])

end Sarkozy.RecordInduction.Selected.Repair
