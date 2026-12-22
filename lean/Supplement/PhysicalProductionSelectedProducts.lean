module

public import Supplement.PhysicalProductionGramProduct
public import Supplement.PhysicalProductionMiddleFamily
public import Supplement.PhysicalProductionClique

/-! The quadratic energies of the selected positive Gram construction on every middle block,
every upper block, every tail prime, and all square-clique primes at least 2¹⁶. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.Structured Sarkozy.TheoremC Sarkozy.BracketEnergy
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.PaperFrame Sarkozy.FourierArithmetic
  Sarkozy.Functional Sarkozy.DensityChain Sarkozy.DensityChain2 Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper Sarkozy.IndexSupport

/-- All sites except the initial square-clique primes with the original digit law. -/
def fullMomentSites (L : ℕ) : ScaleAtom L → Prop
  | .inl (.inl q) => 2^16 ≤ q.1.1
  | _ => True

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (S : MiddleSideInputs hW A ChosenMiddle.prices)
  {d : LedgerInputs.Channel → ℝ}

local notation "ChosenPrefix" => (U.toPrefix (hMR := hMR) (hFour := hFour) ChosenMiddle.prices)
local notation "ChosenRefinement" => (refinementOfMiddle ChosenPrefix (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U S))
variable (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour)
  ChosenMiddle.prices) (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U S))) d)

/-- The local moments used here are all discharged at the actual selected family. -/
theorem unit_full_moment_sites : UnitChangeSites H fullMomentSites := by
  intro L b hb K hK
  rcases b with (q | b) | j
  · exact production_clique_moments (I := ChosenPrefix) (R := signedMiddleRefinements (hMR := hMR) (hFour := hFour) U S)
      H L q (show 2^16 ≤ q.1.1 from hb) K hK
  · cases hs : blockSite b with
    | inl i => exact production_middle_moments (hMR := hMR) (hFour := hFour) U S H L b i hs K hK
    | inr k =>
      let u : UpperPrice.UpperBlock := ⟨k,b,mem_filter.mpr ⟨mem_univ b,hs⟩⟩
      exact production_upper_moments (I := ChosenPrefix) (G := ChosenRefinement) H L u K hK
  · exact production_tail_moments (I := ChosenPrefix) (G := ChosenRefinement) H L j K hK

/-- On the actual positive Gram background, random/fixed products on both sides meet the
physical energy bound after all certified middle, upper, tail and clique increments are
included. The active mask omits only square-clique primes below 2¹⁶. -/
theorem production_selected_gram_products :
    ∃ c : ℝ, 0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (left : Bool) (active : Option (Finset Chamber)),
      let i := physicalInterval left active
      ProductEnergyAt physicalQueryLaw (FiniteLaw.uniform PhysicalQueryIndices) ((productionData H).GB.N₀ L)
        (fun b => open Classical in if fullMomentSites L b then intervalIncrement H left i L b else 0)
        (physicalHalf H L B left active)
        (fun b => open Classical in if fullMomentSites L b then intervalIncrementPrice H left i L b else 0)
        (intervalPrice i) (Real.exp (productionData H).GB.U₀ * (1+scaleU blockScale (modulus paperPr paperH)
          (cliqueConstant paperM0 paperEP) stageTau L))
        ((productionData H).Y L B) (c*(L:ℝ)^(-cancellationDecay)*density (blockScale*L) B)) :=
  production_gram_products_on (I := ChosenPrefix) (G := ChosenRefinement) H fullMomentSites (unit_full_moment_sites (hMR := hMR) (hFour := hFour) U S H)

end Sarkozy.RecordInduction.Selected.Repair
