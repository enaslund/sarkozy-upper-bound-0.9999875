module

public import Supplement.PhysicalSelectedJointBackground

/-! Lower signed Gram comparison on the full physical mean test. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.Structured Sarkozy.TheoremC Sarkozy.BracketEnergy
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.PaperFrame Sarkozy.FourierArithmetic
  Sarkozy.Functional Sarkozy.DensityChain Sarkozy.DensityChain2 Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper
  Sarkozy.IndexSupport Sarkozy.Comparison Sarkozy.DensityFibre Sarkozy.RecordInduction.Production
  Sarkozy.TheoremCBlock.Structured

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "D" => productionData H
local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP
local notation "PI" => FiniteLaw.uniform PhysicalQueryIndices
local notation "Fₗ" => blockLift paperM0 blocks paperTail

theorem physical_diagonal_background :
    ∃ c : ℝ,0≤c ∧ Param.AtCounterexamples params (D).Y (fun L B =>
      ∀ (Q : ∀ b,TheoremCBlock.AtomMeasure paperM0 blocks paperTail L b) (p : ScaleAtom L → ℝ),
      (∀ b,IsPositiveRecord (Q b)) → (∀ b,mass (Q b) ≤ LargeSums.incPrice D L b) →
      (∀ b,RecordMoment (Q b) params.densityExponent) → (∀ b,0≤p b) →
      (∀ b,mass (Q b)*((leastSquare (mods L b):ℕ):ℝ)^decay ≤ p b) →
      -(((1+scaleU blockScale M₀ Qc stageTau L)*(D).Y L B*(D).GB.Rerr)*(∏b,(1+p b))+remainder c L B) ≤
        diagonalIntegral (tensorLaw fun b => (D).GB.N L b+Q b) (Fₗ L B) -
        diagonalIntegral (tensorLaw fun b => (D).GB.N₀ L b+Q b) (Fₗ L B)) := by
  obtain ⟨c,hc,gram⟩ := physical_mean_background H
  refine ⟨c,hc,?_⟩
  filter_upwards [gram] with L hL
  intro C hC hi B hB hY Q p hq hmass hm hp hs
  have h := (abs_le.mp (hL C hC hi B hB hY Q p hq hmass hm hp hs)).1
  simpa only [form_barHalf_eq_diagonal,remainder] using h

end Sarkozy.RecordInduction.Selected.Repair
