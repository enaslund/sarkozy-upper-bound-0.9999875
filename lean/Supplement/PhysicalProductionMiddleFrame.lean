module

public import Supplement.PhysicalProductionMiddle
public import Supplement.PhysicalMatchingBudget

/-! Identify the three middle increments as full functionals of the original selected
records, including the unreplaced comparison diagonals and the four added matching records. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Production

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PartVRecords Sarkozy.Labellings Sarkozy.TheoremC
  Sarkozy.UpperComparison Sarkozy.Comparison Sarkozy.Structured Sarkozy.RecordExpansion
  Sarkozy.EnvelopeEnergiesPaper Sarkozy.MiddleComparison Sarkozy.SignedComponents
  Sarkozy.BlockFrame Sarkozy.BlockSpecPaper Sarkozy.FirstStagePaper Sarkozy.DensityUpgrade
  Sarkozy.MiddleRecords Sarkozy.CancellationSteps Sarkozy.MainAnchor Sarkozy.MiddleRefinement
  Sarkozy.RecordInduction.Selected Sarkozy.RecordInduction.Selected.Repair

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    {D : FrameData X} {acc : X → X → Prop} {E : Type} {Q : Queries E}

/-- Unnormalized functional of the comparison diagonals, optionally using the single-layer
fold companions on the matching sides. -/
noncomputable def middleEnvelopeMeasure (R : Replacements D acc Q) (companion : Bool)
    (fp : Fin 2 → ℝ) : SlotMeasure X :=
  tildeMeasure (middleEnvelopePrice R fp) (fun t => middleDiagonal D.F (middleEnvelopeIndex companion t))

noncomputable def middleWrapMeasure (R : Replacements D acc Q) : SlotMeasure X :=
  ∑ t, (R.piT t .sym • envT D t + R.piT t .skew • envT D t)

noncomputable def middleSideMeasure (R : Replacements D acc Q) (k : SideIdx → ℝ) : SlotMeasure X :=
  (∑ j, k j • sideRec D j) +
    ∑ t, if t ∈ replSet then 0 else R.piT t .sym • envT D t + R.piT t .skew • envT D t

omit [Nonempty X] in
private theorem standard_diagonal (t : MiddleTag) :
    envT D t = signedIntegral (middleDiagonal D.F (middleEnvelopeIndex false t)).weight := by
  rcases t with (j|t) | d
  all_goals exact middle_diagonal_eq _ _

theorem middle_wrap_eq (R : Replacements D acc Q) :
    middleWrapMeasure R = middleEnvelopeMeasure R false (fun j =>
      R.piT (.inl (.inl j)) .sym + R.piT (.inl (.inl j)) .skew) := by
  unfold middleWrapMeasure middleEnvelopeMeasure tildeMeasure
  apply sum_congr rfl
  intro t _
  rw [← add_smul,standard_diagonal]
  rcases t with (j|t) | d <;> rfl

/-- The full matching-side sum has the same comparison coefficient and the same law
on all nonfold tags, and precisely the side coefficient and folded companion on each fold. -/
theorem middle_side_eq (R : Replacements D acc Q) (k : SideIdx → ℝ)
    (hk : ∀ s, k (.inr s) = matchPrice D R s) :
    middleSideMeasure R k = middleEnvelopeMeasure R true (fun j => k (.inl j)) := by
  have hstd (t : MiddleTag) : (R.piT t .sym • envT D t + R.piT t .skew • envT D t) =
      (R.piT t .sym + R.piT t .skew) • signedIntegral (middleDiagonal D.F (middleEnvelopeIndex false t)).weight := by
    rw [← add_smul,standard_diagonal]
  unfold middleSideMeasure middleEnvelopeMeasure tildeMeasure
  simp only [Fintype.sum_sum_type,hstd,sideRec,hk,matchPrice,middleEnvelopePrice]
  have he (s : Fin 2) : envT D (.inl (.inr (.inl s))) =
      signedIntegral (middleDiagonal D.F (middleEnvelopeIndex true (.inl (.inr (.inl s))))).weight :=
    middle_diagonal_eq _ _
  simp_rw [he]
  simp [replSet,middleEnvelopeIndex,foldDiag,FrameData.diag,middleDiagonal,midComponent,add_assoc]
  rfl

/-- The selected blocks attain the full moment on the actual algebraic sum. The weights,
inputs and reciprocal square root may have been obtained by dependent specification. -/
theorem physical_middle_measure_moment (b : Blk) (i : Fin 33) (hs : blockSite b = .inl i)
    (hne : MiddleNonempty (primes b)) (root : FiniteLaw (ZMod 6 × Fin 2 → PartV.BlockLabel (primes b)))
    (W : MiddleWeights) (I : MiddleInputs) {r : ℝ} (hr : 0 ≤ r)
    (C : FoldComponents (primes b) hne)
    (hw : W = pieceWeights i) (hI : I = pieceInputs i) (hscale : r = 1/Real.sqrt (blockLeast b:ℝ))
    (companion : Bool) (fp : Fin 2 → ℝ) (hf : ∀ j, 0 ≤ fp j) :
    let κ := ChosenMiddle.prices i
    let R := (ofFoldM (primes b) (classThree_blockPrimes b) hne root W I hr (firstInputs.bmin b)
      C MainFinal2.tPaper MainFinal2.tPaper_nonneg MainFinal2.tPaper_le_one
      (firstInputs.bmin b) κ.sF κ.aF κ.ℓ κ.sE κ.aE).toReplacements
    let K := middleEnvelopeMeasure R companion fp
    ∀ hv : 0 < totalVariation (lawDensity K), MixedLpBound (variationLaw _ hv) (72/params.densityExponent) 1 := by
  subst W I r
  intro κ R K hv
  let μ := fun t => middleDiagonal (middleBlockFieldLaws (primes b) hne root) (middleEnvelopeIndex companion t)
  obtain ⟨ht,he⟩ := variation_eq_weightedCompletion K (middleEnvelopePrice R fp) (middleEnvelopePrice_nonneg R hf)
    μ rfl hv
  rw [he]
  exact physical_middle_envelope_moment b i hs hne root C companion fp hf ht

end Sarkozy.RecordInduction.Production
