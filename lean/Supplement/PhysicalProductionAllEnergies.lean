module

public import Supplement.PhysicalProductionResidualEnergies
public import Supplement.PhysicalProductionSmallCliquePairs

/-! The full signed wrapping and matching energies on the selected physical
records, including the five-draw diagonal at every small square-clique prime. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Sarkozy.PartV Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.Structured Sarkozy.TheoremC Sarkozy.BracketEnergy
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.PaperFrame Sarkozy.FourierArithmetic
  Sarkozy.Functional Sarkozy.DensityChain Sarkozy.DensityChain2 Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper
  Sarkozy.RecordInduction.ClosedClique Sarkozy.CliqueDeletion Sarkozy.DensityMoments

/-- The actual normalized small-prime diagonal has unit price at the published exponent. -/
theorem small_clique_unit_diagonal (q : PrefixCoord) (hp : q.1.1 < 2^16)
    (f : Slot → AtomLabel paperM0 (paperAtomMap blockMap) (.inl q) → ℝ) :
    |(cliqueDeletion blockMap q).env (fun z => ∏ v, f v (z v))| ≤
      ∏ v, (FiniteLaw.uniform _).lpNorm (72/params.densityExponent) (f v) := by
  rw [physical_small_env blockMap q hp]
  have hh := Production.physical_small_copy_moment (p := q.1.1) digitPairs
    (prefixCoord_ne_two q) (prefixCoord_mod_ne_three q) hp (fun v x => f v (alphabet blockMap q x))
  simpa only [one_mul,uniform_lpNorm_comp_equiv] using hh

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (S : MiddleSideInputs hW A ChosenMiddle.prices)
  {d : LedgerInputs.Channel → ℝ}

local notation "ChosenPrefix" => U.toPrefix (hMR := hMR) (hFour := hFour) ChosenMiddle.prices
local notation "ChosenRefinement" => signedMiddleRefinements (hMR := hMR) (hFour := hFour) U S

/-- Every physical increment has unit price at the required moment exponent. -/
theorem production_all_unit_sites {G : Refinement (ChosenPrefix).toFamily}
    (hG : G = refinementOfMiddle (ChosenPrefix) (ChosenRefinement)) (H : ComplementBounds (prefixOnly G) d) :
    UnitChangeSites H (fun _ _ => True) := by
  subst G
  intro L b _ K hK
  by_cases h : fullMomentSites L b
  · exact unit_full_moment_sites (hMR := hMR) (hFour := hFour) U S H L b h K hK
  rcases b with (q|b)|j
  · have hp : q.1.1 < 2^16 := lt_of_not_ge h
    exact production_clique_moments_of_diagonal (I := ChosenPrefix) (R := ChosenRefinement) H L q (small_clique_unit_diagonal q hp) K hK
  · exact (h trivial).elim
  · exact (h trivial).elim

/-- Both wrapping and both matching energies on the comparison family used in the endpoint. -/
theorem production_all_product_energies {G : Refinement (ChosenPrefix).toFamily}
    (hG : G = refinementOfMiddle (ChosenPrefix) (ChosenRefinement)) (H : ComplementBounds (prefixOnly G) d) :
    let F := withAtomPrices (physical H (summability H)) (atomPrices H (summability H))
    F.FixedProductEnergies ∧ F.UniformProductEnergies := by
  subst G
  exact productEnergies_of_unit_sites U S H (production_all_unit_sites U S rfl H)

end Sarkozy.RecordInduction.Selected.Repair
