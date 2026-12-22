module

public import Supplement.PhysicalSelectedJointSingletonSite
public import Supplement.PhysicalProductionResidualEnergies

/-! The selected closing residual after the single-site mean energies have been
restored to their old fold/matching couplings and their own H filling record. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Structured Sarkozy.TheoremC
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.PaperFrame Sarkozy.FourierArithmetic
  Sarkozy.Functional Sarkozy.DensityChain Sarkozy.DensityChain2 Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper
  Sarkozy.IndexSupport Sarkozy.Comparison Sarkozy.DensityFibre Sarkozy.RecordInduction.Production Sarkozy.RecordExpansion
open scoped Topology

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : ChosenMiddle.FoldGrams hW A)
local notation "S₀" => ChosenMiddle.sideInputs hW A g
local notation "I₀" => U.toPrefix (hMR := hMR) (hFour := hFour) ChosenMiddle.prices
local notation "G₀" => refinementOfMiddle I₀ (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U S₀)
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP
variable {d : LedgerInputs.Channel → ℝ} (H : ComplementBounds (prefixOnly (refinementOfMiddle
  (U.toPrefix (hMR := hMR) (hFour := hFour) ChosenMiddle.prices)
  (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (ChosenMiddle.sideInputs hW A g)))) d)

/-- At each middle block the fold and matching restorations have their actual
coefficients. The H filling remains as a separate positive one-block record. -/
noncomputable def singletonRecovered (left : Bool) (L : ℕ) (B : Finset ℤ) : ScaleAtom L → ℝ
  | .inl (.inr b) =>
    let β : ScaleAtom L := .inl (.inr b)
    match blockSite b with
    | .inl i =>
      let hn := blockNonempty hW b
      let D := ChosenMiddle.jointFrame b i hn
      let Y := oneBlockEnergy H L B β
      Y (ChosenMiddle.restoredOneBlock b i hn (ChosenMiddle.physicalFolds hW b)) + Y (D.P⁻¹ • D.Hdiag)
    | .inr _ => oneBlockEnergy H L B β (retainedSiteIncrement H left L β)
  | .inl (.inl q) => let β : ScaleAtom L := .inl (.inl q); oneBlockEnergy H L B β (retainedSiteIncrement H left L β)
  | .inr j => let β : ScaleAtom L := .inr j; oneBlockEnergy H L B β (retainedSiteIncrement H left L β)

theorem singletonRecovered_le (left : Bool) (L : ℕ) (B : Finset ℤ) (β : ScaleAtom L) :
    singletonRecovered U g H left L B β ≤ oneBlockEnergy H L B β (retainedSiteIncrement H left L β) := by
  rcases β with (q|b)|j
  · exact le_rfl
  · cases hs : blockSite b with
    | inr i => simp only [singletonRecovered,hs,le_refl]
    | inl i =>
      simp only [singletonRecovered,hs]
      rw [ChosenMiddle.retainedSiteIncrement_middle U g H left L b i hs,map_add]
      exact add_le_add (physical_oneBlock_credit H L B hs _ (ChosenMiddle.physicalFolds hW b)) le_rfl
  · exact le_rfl

/-- All remaining supports with at least two distinct atoms are kept for the simultaneous
allocation in §24a. -/
noncomputable def recoveredMeanCredit (left : Bool) (L : ℕ) (B : Finset ℤ) :=
  (∑ b,singletonRecovered U g H left L B b) + retainedMultiCredit H left L B

theorem recoveredMeanCredit_le (left : Bool) (L : ℕ) (B : Finset ℤ) :
    recoveredMeanCredit U g H left L B ≤ retainedTagCredit H left L B := by
  rw [retainedTagCredit_split]
  exact add_le_add (sum_le_sum fun b _ => singletonRecovered_le U g H left L B b) le_rfl

/-- A closing residual in old physical fold and matching integrals on all single
middle atoms and the genuine higher-order mean records on every other support. -/
def RecoveredSingletonBound (h : ℝ) : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∃ c : ℝ, 0 ≤ c ∧
    Param.AtCounterexamples params (productionData H).Y fun L B =>
      63*varianceWordLoss U H L B (oneBlockVarianceWords U H L) -
        (recoveredMeanCredit U g H true L B+recoveredMeanCredit U g H false L B)/2 +
        (1+scaleU blockScale M₀ Qc stageTau L)*retainedBackgroundPrice H L*(productionData H).Y L B ≤
      (64*h+e L)*(productionData H).Y L B + remainder c L B

/-- The physical one-block comparison and mean coupons imply the retained-tag
endpoint without any additional marginal, PSD, or energy-production hypothesis. -/
theorem retainedTagBound_of_recoveredSingleton {h : ℝ} (hb : RecoveredSingletonBound U g H h) :
    RetainedTagBound H h := by
  apply retainedTagBound_of_oneBlockVariance U H
  obtain ⟨e,he,c,hc,ht⟩ := hb
  refine ⟨e,he,c,hc,?_⟩
  filter_upwards [ht] with L hL
  intro C hC hi B hB hY
  have hmono {u v w x y z r : ℝ} (h₁ : v ≤ w) (h₂ : x ≤ y) (h₃ : u-(v+x)/2+z ≤ r) :
      u-(w+y)/2+z ≤ r := by linarith only [h₁,h₂,h₃]
  exact hmono (recoveredMeanCredit_le U g H true L B) (recoveredMeanCredit_le U g H false L B) (hL C hC hi B hB hY)

section Transport

local notation "ChosenFamily" => U.toPrefix (hMR := hMR) (hFour := hFour) ChosenMiddle.prices
local notation "NativeSides" => signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (ChosenMiddle.sideInputs hW A g)
variable {G' : Refinement (U.toPrefix (hMR := hMR) (hFour := hFour) ChosenMiddle.prices).toFamily}

/-- Transport the actual bound witness across an equality of its underlying refinement. -/
theorem transferSingletonBounds (hg : G' = refinementOfMiddle ChosenFamily NativeSides)
    (K : ComplementBounds (prefixOnly G') d) : ComplementBounds (prefixOnly (refinementOfMiddle ChosenFamily NativeSides)) d :=
  hg ▸ K

private theorem transported_retained (hg : G' = refinementOfMiddle ChosenFamily NativeSides)
    (K : ComplementBounds (prefixOnly G') d) {h : ℝ}
    (hk : RecoveredSingletonBound U g (transferSingletonBounds U g hg K) h) : RetainedTagBound K h := by
  subst G'
  exact retainedTagBound_of_recoveredSingleton U g K hk

variable (K : ComplementBounds (prefixOnly (blockRefinement (refinementOfMiddle
  (U.toPrefix (hMR := hMR) (hFour := hFour) ChosenMiddle.prices)
  (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (ChosenMiddle.sideInputs hW A g))))) d)

/-- The recovered-singleton condition directly on the bound witness constructed by
the physical main theorem's block, prefix, and complement restrictions. -/
def RecoveredBlockSingletonBound (h : ℝ) : Prop :=
  RecoveredSingletonBound U g (transferSingletonBounds U g (blockRefinement_middle NativeSides) K) h

theorem retainedTagBound_of_recoveredBlockSingleton {h : ℝ} (hk : RecoveredBlockSingletonBound U g K h) :
    RetainedTagBound K h :=
  transported_retained U g (blockRefinement_middle NativeSides) K hk

end Transport

end Sarkozy.RecordInduction.Selected.Repair
