module

public import Supplement.PhysicalProductionTermEnergy
public import Supplement.PhysicalEnvelopeIdentificationAllowance
public import Supplement.PhysicalMiddleRefinement
public import Sarkozy.DensityChain2.Mixture

/-! Unit mixed moments for the actual matching and wrapping increments on the iid part of
the square-clique prefix. The smaller prefix primes keep their separate digit allowance. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PaperFrame Sarkozy.Functional
  Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.TheoremC Sarkozy.Structured Sarkozy.EnvelopeInputs Sarkozy.UpperComparison
  Sarkozy.EnvelopesPaper Sarkozy.ComparisonLawPaper Sarkozy.RecordInduction.BlockClosing
  Sarkozy.CliqueDeletion Sarkozy.RecordInduction.ClosedClique
open Sarkozy.TheoremCBlock.Structured (wrapInc envIncL envIncR)

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {d : LedgerInputs.Channel → ℝ}
  {R : MiddleRefinements I} (H : ComplementBounds (prefixOnly (refinementOfMiddle I R)) d)

local notation "D" => productionData H
local notation "blocks" => paperAtomMap blockMap

private theorem prefix_wrap {G : Refinement I.toFamily} (J : ComplementBounds (prefixOnly G) d)
    (L : ℕ) (β : PaperAtom Blk) :
    TheoremCBlock.Structured.wrapInc (productionData J) L (.inl β) =
      ∑ t : (I.toFamily.pre β).T, ((I.toFamily.pre β).πt t .sym • (I.toFamily.pre β).D t .sym +
        (I.toFamily.pre β).πt t .skew • (I.toFamily.pre β).D t .skew) := rfl

private theorem matching_extra {G : Refinement I.toFamily} (J : ComplementBounds (prefixOnly G) d)
    (L : ℕ) (b : ScaleAtom L) (hr : (onOthers (prefixOnly G)).repl L b = ∅) :
    (onOthers (prefixOnly G)).extra L b = TheoremCBlock.Structured.wrapInc (productionData J) L b := by
  unfold EnvelopeRefinement.extra TheoremCBlock.Structured.wrapInc
  apply sum_congr rfl
  intro t _
  simp only [EnvelopeRefinement.normCoef,hr,notMem_empty,↓reduceIte,sum_changeType]
  rfl

/-- Both signed changes use the same physical reserved diagonal. -/
theorem wrapInc_clique_eq (L : ℕ) (q : PrefixCoord) :
    wrapInc D L (.inl (.inl q)) =
      (PaperClique.symWeight blockMap q I.sixQueries + PaperClique.skewWeight q I.sixQueries) •
        (cliqueDeletion blockMap q).env :=
  (prefix_wrap H L (.inl q)).trans (PaperClique.chosen_envelope_congrLam blockMap q I.sixQueries
    (paperLam_inl hW (spec A hW) (TailCorrCore.tailInputsCorr hW hMR hFour) firstInputs q).symm)

attribute [local irreducible] kept otherAtoms

/-- At a clique there are no additional matching records, so both matching increments use
the physical norm envelope. -/
theorem matching_clique_eq (L : ℕ) (q : PrefixCoord) :
    envIncL D L (.inl (.inl q)) = wrapInc D L (.inl (.inl q)) ∧
    envIncR D L (.inl (.inl q)) = wrapInc D L (.inl (.inl q)) := by
  let b : ScaleAtom L := .inl (.inl q)
  let G := onOthers (prefixOnly (refinementOfMiddle I R))
  have hkL (k : G.IK L b) : G.kL L b k = 0 := Empty.elim k
  have hkR (k : G.IK L b) : G.kR L b k = 0 := Empty.elim k
  have hrepl : G.repl L b = ∅ := by
    simp only [b,G,onOthers,prefixOnly,EnvelopeRefinement.restrictAtoms,Sum.isLeft_inl,↓reduceIte]
    split_ifs <;> rfl
  have he : G.extra L b = wrapInc D L b := matching_extra H L b hrepl
  constructor
  · change (∑ k, G.coefL L b k • G.recd L b k) = _
    rw [G.sum_coefL_smul]
    simp only [hkL,zero_smul,sum_const_zero,zero_add,he,b]
  · change (∑ k, G.coefR L b k • G.recd L b k) = _
    rw [G.sum_coefR_smul]
    simp only [hkR,zero_smul,sum_const_zero,zero_add,he,b]

/-- For any normalized nonnegative measure the functional version of the mixed moment
passes to the variation law of any positive multiple. -/
private theorem variation_of_positive_multiple {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    (K : SlotMeasure X) (hK : IsProbability K) {c p : ℝ} (hc : 0 ≤ c)
    (h : ∀ f : Slot → X → ℝ, |K (fun z => ∏ v, f v (z v))| ≤ ∏ v, (FiniteLaw.uniform X).lpNorm p (f v))
    (hv : 0 < totalVariation (lawDensity (c • K))) : MixedLpBound (variationLaw _ hv) p 1 := by
  have hnon (z) : 0 ≤ lawDensity K z := DensityChain2.lawDensity_nonneg_of_isNonneg hK.1 z
  have ht : totalVariation (lawDensity (c • K)) = c := by
    change (∑ z, |lawDensity (c • K) z|) = _
    simp_rw [RecordExpansion.lawDensity_smul,abs_mul,abs_of_nonneg hc]
    rw [← mul_sum,sum_abs_lawDensity_eq_mass K hK.1,hK.2,mul_one]
  have hc' := hv.trans_eq ht
  intro f
  have he : (variationLaw _ hv).expect (fun z => ∏ v, f v (z v)) = K (fun z => ∏ v, f v (z v)) := by
    rw [apply_eq_sum_lawDensity K (fun z => ∏ v, f v (z v))]
    apply sum_congr rfl
    intro z _
    change (|lawDensity (c • K) z| / totalVariation (lawDensity (c • K))) * _ = _
    rw [ht,RecordExpansion.lawDensity_smul,abs_of_nonneg (mul_nonneg hc (hnon z)),mul_div_cancel_left₀ _ hc'.ne']
  rw [he,one_mul]
  exact h f

/-- Transfer a diagonal moment to all three physical increments of the same clique atom. -/
theorem production_clique_moments_of_diagonal (L : ℕ) (q : PrefixCoord) (hdiag : ∀ f : Slot → AtomLabel paperM0 blocks (.inl q) → ℝ,
      |(cliqueDeletion blockMap q).env (fun z => ∏ v, f v (z v))| ≤
        ∏ v, (FiniteLaw.uniform _).lpNorm (72/params.densityExponent) (f v))
    (K : TheoremCBlock.AtomMeasure paperM0 blocks paperTail L (.inl (.inl q)))
    (hk : productionChangeAt H L (.inl (.inl q)) K) (hv : 0 < totalVariation (lawDensity K)) :
    MixedLpBound (variationLaw _ hv) (72/params.densityExponent) 1 := by
  have he : K = (PaperClique.symWeight blockMap q I.sixQueries + PaperClique.skewWeight q I.sixQueries) • (cliqueDeletion blockMap q).env := by
    unfold productionChangeAt at hk
    rw [(matching_clique_eq H L q).1,(matching_clique_eq H L q).2,wrapInc_clique_eq H L q] at hk
    simpa only [or_self] using hk
  subst K
  let del := cliqueDeletion blockMap q
  have hp : IsProbability del.env := (envelope_of_law reservedCut del.κ del.κ_unif).1
  have pos := PaperClique.weights_nonneg blockMap q I.sixQueries
  exact variation_of_positive_multiple del.env hp (add_nonneg pos.1 pos.2) hdiag hv

/-- The true change moments on all square-clique prefix primes at least `2^16`, for every
cut choice used in the envelope comparison. -/
theorem production_clique_moments (L : ℕ) (q : PrefixCoord) (hq : 2^16 ≤ q.1.1)
    (K : TheoremCBlock.AtomMeasure paperM0 blocks paperTail L (.inl (.inl q)))
    (hk : productionChangeAt H L (.inl (.inl q)) K) (hv : 0 < totalVariation (lawDensity K)) :
    MixedLpBound (variationLaw _ hv) (72/params.densityExponent) 1 :=
  production_clique_moments_of_diagonal H L q (physical_diagonal blockMap q hq) K hk hv

end Sarkozy.RecordInduction.Selected.Repair
