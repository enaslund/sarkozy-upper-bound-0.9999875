module

public import Supplement.PhysicalSelectedJointVarianceWords
public import Supplement.PhysicalProductionSharpTerms

/-! The unweighted E1 energy on a nonempty set of records, with the reference
law at every other site and all slots evaluated on the actual integer set. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.PaperFrame Sarkozy.DensityFibre
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production
  Sarkozy.BracketEnergy Sarkozy.EnvelopeEnergiesPaper Sarkozy.FourierArithmetic Sarkozy.Structured
  Sarkozy.DensityChain Sarkozy.DensityChain2 Sarkozy.IndexSupport Sarkozy.EnvelopeInputs Sarkozy.Functional
  Sarkozy.EnvelopeSteps Sarkozy.Comparison Sarkozy.RecordExpansion
open scoped Topology

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP
local notation "Fₗ" => blockLift paperM0 blocks paperTail
local notation "PI" => FiniteLaw.uniform PhysicalQueryIndices

private theorem expect_const_on {X : Type} [Fintype X] (μ : FiniteLaw X) (f : X → ℝ) (p : ℝ)
    (h : ∀ x,μ.weight x ≠ 0 → f x=p) : μ.expect f = p := by
  calc μ.expect f = μ.expect (fun _ => p) := sum_congr rfl fun x _ => by
         by_cases hx : μ.weight x=0
         · simp [hx]
         · rw [h x hx]
       _ = _ := μ.expect_const _

theorem physical_whole_energy (L : ℕ) (B : Finset ℤ) (K : ∀ b,TheoremCBlock.AtomMeasure paperM0 blocks paperTail L b)
    (u : Chamber → reservedCut.Half) :
    physicalQueryLaw.expect (fun j => (PI).expect (productionEnergy H L B K u (some (∅,0)) j)) =
      |diagonalIntegral (tensorLaw K) (Fₗ L B)| := by
  apply expect_const_on
  intro j hj
  apply expect_const_on
  intro ω _
  rw [productionEnergy_eq_datum H L B K u (some (∅,0)) j hj ω,diagonalIntegral_blockLift_eq_crt blocks L (paper_pairwise L)]
  have he (v) : physicalDatum H L u (some (∅,0)) j ω v = wholeDatum L := by
    simp only [physicalDatum,fixSlots,slotDatum,fixDatum,notMem_empty,ite_false]
    split <;> rfl
  simp only [he,←unchangedInput_eq_paperForm]
  rfl

/-- Uniform small-set production of the physical diagonal for arbitrary positive
records of unit mixed moment. The price has no extra interval or query factor. -/
theorem physical_plain_small :
    ∃ c : ℝ, 0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (E : Finset (ScaleAtom L)) (K : ∀ b,TheoremCBlock.AtomMeasure paperM0 blocks paperTail L b),
      E.Nonempty → (∀ b ∈ E,IsPositiveRecord (K b)) →
      (∀ b ∈ E,∀ hv : 0 < totalVariation (lawDensity (K b)),MixedLpBound (variationLaw _ hv) (72/params.densityExponent) 1) →
      (∀ b ∉ E,K b=(productionData H).R.law paperTail L b) →
      (∏ b,((if b ∈ E then atomQ blocks paperTail paperPP paperEP L b else 1 : ℕ):ℝ)) ≤ ((blockScale*L:ℕ):ℝ)^stageTau →
      |diagonalIntegral (tensorLaw K) (Fₗ L B)| ≤ selectionVariation L E K *
        ((1+scaleU blockScale M₀ Qc stageTau L)*((stepR (mods L) E 1:ℕ):ℝ)^decay*(productionData H).Y L B+
          c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B)) := by
  obtain ⟨c,hc,ht⟩ := production_small_from_moments H
  refine ⟨c,hc,?_⟩
  filter_upwards [ht] with L hL
  intro C hC hi B hB hY E K hE hpos hm hoff hsmall
  have hh := hL C hC hi B hB hY E K hE hpos hm hoff hsmall (productionData H).S.Q.u
    (productionData H).S.Q.hu (some (∅,0))
  rw [physical_whole_energy] at hh
  simpa only [intervalPrice,card_empty,pow_zero,mul_one] using hh

end Sarkozy.RecordInduction.Selected.Repair
