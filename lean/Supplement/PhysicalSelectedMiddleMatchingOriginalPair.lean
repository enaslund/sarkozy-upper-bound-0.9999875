module

public import Supplement.PhysicalSelectedMiddleMatchingEnvelopePrice
public import Supplement.PhysicalSelectedMiddleMatchingTwoEnergy

/-! The two signed CP4 changes at their original distinct sites, the original
first stage everywhere else, and the single Gram-envelope correction. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Sarkozy.TheoremC Sarkozy.TheoremCBlock Sarkozy.PartV Sarkozy.PartVLaws
  Sarkozy.BlockSpecPaper Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.FirstStagePaper Sarkozy.BlockAnchor Sarkozy.RecordInduction.BlockClosing
  Sarkozy.RecordInduction.Production Sarkozy.Structured Sarkozy.Comparison Sarkozy.ClassData
  Sarkozy.MiddleRefinement Sarkozy.MiddleComparison Sarkozy.EnvelopeSteps Sarkozy.Envelopes
  Sarkozy.RecordExpansion Sarkozy.SignedComponents ChosenMiddle MatchingPair

set_option synthInstance.maxSize 1024
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A)
variable {G : Refinement (U.toPrefix (hMR:=hMR) (hFour:=hFour) prices).toFamily} {d : LedgerInputs.Channel→ℝ}
  (H : ComplementBounds (I:=(U.toPrefix (hMR:=hMR) (hFour:=hFour) prices).toFamily)
    (prefixOnly (I:=U.toPrefix (hMR:=hMR) (hFour:=hFour) prices) G) d)
local notation "D" => productionData H
local notation "blocks" => paperAtomMap blockMap

theorem original_cp4_pair (L : ℕ) (b c : Blk) (hne : b≠c) (i j : Fin 33) (hb : blockSite b=.inl i) (hc : blockSite c=.inl j) :
    let a : ScaleAtom L := .inl (.inr b)
    let e : ScaleAtom L := .inl (.inr c)
    let α:=(meanMatchingResources hW L a).1
    let β:=(meanMatchingResources hW L e).1
    let S:=twoBlocks L b c
    let CL:=(D).CL
    ∃ tagB : Fin 2 ↪ _, ∃tagC : Fin 2 ↪ _,∀s t : Bool,
      CL.D L a (tagB (orientation s)) .skew=diagonal hW b s ∧
      CL.D L e (tagC (orientation t)) .skew=diagonal hW c t ∧ ∀ B : Finset ℤ,
      let F:=blockLift paperM0 blocks paperTail L B
      let F₂:=fun z=>F (mergeTwo a e z)
      let Z:=changePart .skew (CL.Δ L a (tagB (orientation s)))
      let W:=changePart .skew (CL.Δ L e (tagC (orientation t)))
      |diagonalIntegral (tensorLaw (Function.update (Function.update ((D).FS.lam L) a Z) e W)) F| ≤
        (α*β)*(jointEnergy (varianceLaw hW b c s t) (invariantOut U H L S) F₂+
        (κHQ (classIndex s t):ℝ)*jointEnergy (pairDiagonal hW b c s t) (genericOut U H L S) F₂+
        (jointEnergy (placedEnvelope hW b c s t (weight s t)) (NOut (D) L S) F₂-
         jointEnergy (placedEnvelope hW b c s t (weight s t)) (N0Out (D) L S) F₂))+
        remPolynomial b c α β*jointEnergy (pairDiagonal hW b c s t) (NOut (D) L S) F₂ := by
  let a : ScaleAtom L := .inl (.inr b)
  let e : ScaleAtom L := .inl (.inr c)
  have hae : a≠e := fun h=>hne (Sum.inr.inj (Sum.inl.inj h))
  obtain ⟨tb,hB⟩:=selected_arm_brackets U H L b i hb
  obtain ⟨tc,hC⟩:=selected_arm_brackets U H L c j hc
  refine ⟨tb,tc,fun s t=>⟨(hB s).1,(hC t).1,fun B=>?_⟩⟩
  intro F F₂ Z W
  have eq:=updated_pair_energy a e hae ((D).FS.lam L) Z W F
  exact (congrArg abs eq).trans_le (signed_exterior_residual U H L (twoBlocks L b c) b c s t
    (meanResources_order hW L a).1 (meanResources_order hW L e).1 Z W (hB s).2 (hC t).2 F₂)

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
