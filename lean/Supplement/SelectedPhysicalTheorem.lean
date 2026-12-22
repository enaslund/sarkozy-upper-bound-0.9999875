module

public import Supplement.PublishedPartition
public import Supplement.SelectedCharacterEstimates
public import Supplement.SelectedMiddleCollisionVerified
public import Supplement.SelectedMiddleUniformChamberVerified
public import Supplement.SelectedMiddleCoherentStarPairVerified
public import Supplement.SelectedMiddleL20Upper
public import Supplement.SelectedMiddleRootTiltPhysicalIndividual
public import Supplement.SelectedUpperRootHistoricalBands
public import Supplement.SelectedUpperFEPositive
public import Supplement.SelectedHistogramFirstThirtyParts
public import Supplement.PhysicalSelectedLeadingStar
public import Supplement.PhysicalSelectedSignedGrams
public import Supplement.PhysicalUpperLineSwapSelected
public import Supplement.PhysicalSelectedJointVerifiedCharges
public import Supplement.PhysicalSelectedJointParityAllocation
public import Supplement.PhysicalSelectedJointAllowanceClosing
public import Supplement.PhysicalSelectedJointAllowancePrices
public import Supplement.PhysicalJointBound
public import Supplement.PhysicalProductionAllEnergies
public import Supplement.SharpSquareVerified
public import Sarkozy.ThetaOne.Main

/-! The published exponent using the external character inputs and a single
common physical construction. The middle budgets, the signed Grams on every sector,
the fixed and uniform envelope energies, and the sharp parent-to-child comparison are derived. The comparison uses the manuscript’s twelve-query tail
record schedule and its corrected physical laws. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected

open Sarkozy.CancellationSteps Sarkozy.PartVLaws Sarkozy.BlockAnchor Sarkozy.MainTarget
open Sarkozy.MainAnchor Sarkozy.BlockSpecPaper Sarkozy.FirstStagePaper Sarkozy.EnvelopesPaper
open Sarkozy.RecordInduction.BlockClosing

/-- The only remaining upper laws are the eight LR and RL records. The ten other active states have physical replacements at the printed budgets. The remaining allocation estimate prices the signed comparison words against restored singleton and retained multi-site credits on that same family. -/
def PhysicalEstimatesAtPrice (w : Target.Weil) (m : Target.MovingRoot) (f : Target.FourCycle)
    (A : LocalInputs) (anchor : StagePrice.AnchorCharges) (price : ℝ) : Prop :=
  ∃ O : Repair.MergeLineRecords w A,
    let U := ((((O.toRemaining f).toLine f).toOutside f).toOther f).toUpperRecordInputs
    let gram := Repair.ChosenMiddle.foldGrams_of_prime w (Repair.ChosenMiddle.primeFolds_of_centered w (Repair.ChosenMiddle.centeredPrimeGrams w A))
    let S := Repair.ChosenMiddle.sideInputs w A gram
    let I := U.toPrefix (hMR := m) (hFour := f) Repair.ChosenMiddle.prices
    let c := Repair.ChosenMiddle.comparisonBudgets_of_fold (hMR := m) (hFour := f) U anchor (Repair.ChosenMiddle.comparisonFolds w A)
    let B := Repair.ChosenMiddle.ComparisonBudgets.toSignedMiddleBudgets U gram anchor c
    let P := (Repair.SignedMiddleBudgets.toFixedMiddleBudgets U S B).toMiddleComplementBounds I
    let H := P.toPrefixBounds.toComplementBounds
    Repair.PricedVarianceBlockBound U gram H price ∨ Repair.PairedProductVarianceBlockBound U gram H true price ∨
      Repair.SingletonExteriorBlockBound U gram H true price ∨ Repair.FourFamilyExteriorBlockBound U gram H true price ∨
      Repair.SeparatedPhysicalBlockBound U gram H true price ∨
      Repair.PublishedMiddlePrice.SignedAtRemainingBudget U gram H true price

/-- The original six alternatives at the allowance obtained from the published ledger. -/
def RemainingPhysicalEstimates (w : Target.Weil) (m : Target.MovingRoot) (f : Target.FourCycle)
    (A : LocalInputs) (anchor : StagePrice.AnchorCharges) : Prop :=
  PhysicalEstimatesAtPrice w m f A anchor
    ((LedgerInputs.ledger LedgerInputs.publishedChannels).jointConstant+(1-Sarkozy.closingCap))

/-- Assemble the remaining root and upper inputs with the proved uniform and individual L21 operators and upper chamber estimates. -/
theorem operators_of_residual_roots (w : Target.Weil) (m : Target.MovingRoot) (f : Target.FourCycle)
    (roots : MiddleRoot.ChamberCoherentEstimates)
    (upper : UpperPrime.ResidualBandPrimeInputs) : RootUpperOperatorInputs :=
  ⟨(MiddleRoot.twoLayerPrimeEstimates_iff w).mp
    (MiddleRoot.twoLayerPrimeEstimates_of_refined w m f
      (MiddleRoot.refinedTwoLayerEstimates_of_components w (MiddleRoot.componentTwoLayerEstimates_of_chamberCoherent w roots))), upper.toActive w m f⟩

/-- Use the physical chamber variance and balanced collision deletion on all
26 uniform rows. Their positive side now only prices the raw nonstar
operator on translation-invariant, mean-zero vectors. -/
theorem operators_of_chamber_nonstars (w : Target.Weil) (m : Target.MovingRoot) (f : Target.FourCycle)
    (ao : Target.AhlgrenOno) (roots : MiddleRoot.ChamberNonstarEstimates)
    (upper : UpperPrime.ResidualBandPrimeInputs) : RootUpperOperatorInputs :=
  operators_of_residual_roots w m f (MiddleRoot.chamberCoherentEstimates_of_nonstar w ao roots) upper

/-- The positive chamber estimate on every uniform piece follows from the
physical two-witness cover, completion variance and collision bound. -/
theorem operators_of_chamber_lower (w : Target.Weil) (m : Target.MovingRoot) (f : Target.FourCycle)
    (ao : Target.AhlgrenOno) (roots : MiddleRoot.ChamberLowerTiltedEstimates)
    (upper : UpperPrime.ResidualBandPrimeInputs) : RootUpperOperatorInputs :=
  operators_of_residual_roots w m f (MiddleRoot.chamberCoherentEstimates_of_lower w ao f roots) upper

/-- Replace the 26 negative uniform chamber rows by their core-pin tests.
The four nonlinear private pins and multiple collisions have explicit prices. -/
theorem operators_of_core_pins (w : Target.Weil) (m : Target.MovingRoot) (f : Target.FourCycle)
    (ao : Target.AhlgrenOno) (roots : MiddleRoot.ChamberCorePinTiltedEstimates)
    (upper : UpperPrime.ResidualBandPrimeInputs) : RootUpperOperatorInputs :=
  operators_of_chamber_lower w m f ao (MiddleRoot.chamberLowerTiltedEstimates_of_corePins roots) upper

/-- The 26 negative chamber tests use independent halves and only the
twenty constant pin kernels. All nonlinear pin-incidence errors are proved. -/
theorem operators_of_constant_pins (w : Target.Weil) (m : Target.MovingRoot) (f : Target.FourCycle)
    (ao : Target.AhlgrenOno) (roots : MiddleRoot.ChamberConstantPinTiltedEstimates)
    (upper : UpperPrime.ResidualBandPrimeInputs) : RootUpperOperatorInputs :=
  operators_of_core_pins w m f ao (MiddleRoot.chamberCorePinTiltedEstimates_of_constantPins f roots) upper

/-- The Schur decomposition and the 42 rectangle classes derive the uniform
negative forms from the scalar data on the actual two half laws. -/
theorem operators_of_chamber_schur (w : Target.Weil) (m : Target.MovingRoot) (f : Target.FourCycle)
    (ao : Target.AhlgrenOno) (roots : MiddleRoot.ChamberSchurTiltedEstimates)
    (upper : UpperPrime.ResidualBandPrimeInputs) : RootUpperOperatorInputs :=
  operators_of_constant_pins w m f ao (MiddleRoot.chamberConstantPinTiltedEstimates_of_schur w ao f roots) upper

/-- Use the historical ordered nonstar cover in the high bands. Only
its two finite span budgets and the lower prime-range estimates are supplied. -/
theorem operators_of_historical_bands (w : Target.Weil) (m : Target.MovingRoot) (f : Target.FourCycle)
    (ao : Target.AhlgrenOno) (roots : MiddleRoot.ChamberSchurTiltedEstimates)
    (upper : UpperPrime.HistoricalResidualBandInputs) : RootUpperOperatorInputs :=
  operators_of_chamber_schur w m f ao roots (upper.toResidual w m f)

/-- The physical Schur estimate at every printed uniform price leaves the seven
tilted chamber rows and the final coherent layer in the middle hypothesis. -/
theorem operators_of_tilted_and_historical (w : Target.Weil) (m : Target.MovingRoot) (f : Target.FourCycle)
    (ao : Target.AhlgrenOno) (roots : MiddleRoot.TiltedChamberCoherentEstimates)
    (upper : UpperPrime.HistoricalResidualBandInputs) : RootUpperOperatorInputs :=
  operators_of_historical_bands w m f ao (MiddleRoot.chamberSchurTiltedEstimates_of_tilted w ao roots) upper

/-- At the published positive chamber prices, only the six negative
independent forms and the two coherent cuts remain among the middle inputs. -/
theorem operators_of_individual_negative_and_historical (w : Target.Weil) (m : Target.MovingRoot)
    (f : Target.FourCycle) (ao : Target.AhlgrenOno) (roots : MiddleRoot.IndividualNegativeCoherentEstimates)
    (upper : UpperPrime.HistoricalResidualBandInputs) : RootUpperOperatorInputs :=
  operators_of_tilted_and_historical w m f ao (MiddleRoot.tiltedChamberCoherentEstimates_of_individualNegative w ao f roots) upper

/-- The coherent positive chamber estimate on the last piece also follows
from the character inputs. -/
theorem operators_of_negative_chambers_and_historical (w : Target.Weil) (m : Target.MovingRoot)
    (f : Target.FourCycle) (ao : Target.AhlgrenOno) (roots : MiddleRoot.NegativeChamberCoherentLayerEstimates)
    (upper : UpperPrime.HistoricalResidualBandInputs) : RootUpperOperatorInputs :=
  operators_of_individual_negative_and_historical w m f ao
    (MiddleRoot.individualNegativeCoherentEstimates_of_negativeChamber w ao f roots) upper

/-- On the last middle piece, a lower form for the independent rectangle
linear error yields the complete physical chamber lower bound. -/
theorem operators_of_independent_linear_and_historical (w : Target.Weil) (m : Target.MovingRoot)
    (f : Target.FourCycle) (ao : Target.AhlgrenOno) (roots : MiddleRoot.IndependentLinearCoherentLayerEstimates)
    (upper : UpperPrime.HistoricalResidualBandInputs) : RootUpperOperatorInputs :=
  operators_of_negative_chambers_and_historical w m f ao (MiddleRoot.negativeChamber_of_independentLinear w ao f roots) upper

/-- The coherent linear error is reduced to the signed interaction of its
star terms. All terms containing a nonstar and the rank/rank term are priced. -/
theorem operators_of_coherent_stars_and_historical (w : Target.Weil) (m : Target.MovingRoot)
    (f : Target.FourCycle) (ao : Target.AhlgrenOno) (roots : MiddleRoot.StarCoherentLayerEstimates)
    (upper : UpperPrime.HistoricalResidualBandInputs) : RootUpperOperatorInputs :=
  operators_of_independent_linear_and_historical w m f ao (MiddleRoot.independentLinear_of_star w f roots) upper

theorem operators_of_star_pairs_and_historical (w : Target.Weil) (m : Target.MovingRoot)
    (f : Target.FourCycle) (ao : Target.AhlgrenOno) (roots : MiddleRoot.StarPairCoherentLayerEstimates)
    (upper : UpperPrime.HistoricalResidualBandInputs) : RootUpperOperatorInputs :=
  operators_of_coherent_stars_and_historical w m f ao (MiddleRoot.star_of_starPair w f roots) upper

/-- The coherent chamber now has both signs at its physical published price. -/
theorem operators_of_individual_lower_and_historical (w : Target.Weil) (m : Target.MovingRoot)
    (f : Target.FourCycle) (ao : Target.AhlgrenOno) (roots : MiddleRoot.IndividualLowerCoherentLayerEstimates)
    (upper : UpperPrime.HistoricalResidualBandInputs) : RootUpperOperatorInputs :=
  operators_of_star_pairs_and_historical w m f ao (MiddleRoot.starPair_of_individualLowerCoherentLayer w f roots) upper

/-- Local prime inputs obtained from the indicated middle and upper operator estimates. -/
theorem localInputs_of_operators (w : Target.Weil) (m : Target.MovingRoot) (f : Target.FourCycle)
    (ao : Target.AhlgrenOno) (roots : MiddleRoot.IndividualLowerCoherentLayerEstimates)
    (upper : UpperPrime.HistoricalResidualBandInputs) : LocalInputs :=
  ((operators_of_individual_lower_and_historical w m f ao roots upper).toSinglePin.toCollision.toOrbit.toReducedOperatorInputs.toOperatorInputs.withRows w).toPrimeLocalInputs.toReducedLocalInputs.toLocalInputs

/-- The selected induction from the two per-piece partition sums, independently
of the algorithm that certifies them, at any strictly closing joint price. -/
theorem bounds_at_partition_charges (hW : Target.Weil) (hMR : Target.MovingRoot) (hFour : Target.FourCycle)
    (ao : Target.AhlgrenOno) (roots : MiddleRoot.IndividualLowerCoherentLayerEstimates)
    (upper : UpperPrime.HistoricalResidualBandInputs) (bmor : Target.BMOR)
    (anchor : StagePrice.AnchorCharges) (price : ℝ)
    (close : let l := LedgerInputs.ledger LedgerInputs.publishedChannels
      Comparison.jointTheta 6 l.L₀ l.J (wrapCost l) price < 1)
    (physical : PhysicalEstimatesAtPrice hW hMR hFour
      (localInputs_of_operators hW hMR hFour ao roots upper) anchor price) :
    Target.SarkozyBound Target.epsPaper ∧ Target.SarkozyBound (1/100000) := by
  let A := localInputs_of_operators hW hMR hFour ao roots upper
  obtain ⟨O,coupons⟩ := physical
  let U := ((((O.toRemaining hFour).toLine hFour).toOutside hFour).toOther hFour).toUpperRecordInputs
  let gram := Repair.ChosenMiddle.foldGrams_of_prime hW (Repair.ChosenMiddle.primeFolds_of_centered hW (Repair.ChosenMiddle.centeredPrimeGrams hW A))
  let S := Repair.ChosenMiddle.sideInputs hW A gram
  let I := U.toPrefix (hMR := hMR) (hFour := hFour) Repair.ChosenMiddle.prices
  let R := Repair.signedMiddleRefinements (hMR := hMR) (hFour := hFour) U S
  let c := Repair.ChosenMiddle.comparisonBudgets_of_fold (hMR := hMR) (hFour := hFour) U anchor (Repair.ChosenMiddle.comparisonFolds hW A)
  let B := Repair.ChosenMiddle.ComparisonBudgets.toSignedMiddleBudgets U gram anchor c
  let P := (Repair.SignedMiddleBudgets.toFixedMiddleBudgets U S B).toMiddleComplementBounds I
  let H := P.toPrefixBounds.toComplementBounds
  let F := withAtomPrices (Repair.physical H (Repair.summability H)) (Repair.atomPrices H (Repair.summability H))
  have tilted := (MiddleRoot.tiltedChamberCoherentEstimates_of_individualNegative hW ao hFour
    (MiddleRoot.individualNegativeCoherentEstimates_of_negativeChamber hW ao hFour
      (MiddleRoot.negativeChamber_of_independentLinear hW ao hFour (MiddleRoot.independentLinear_of_star hW hFour (MiddleRoot.star_of_starPair hW hFour (MiddleRoot.starPair_of_individualLowerCoherentLayer hW hFour roots)))))).tilted
  have positive : Repair.PositiveVarianceBlockBound U gram H
      price := by
    rcases coupons with paid | paired | exterior | families | separate
    · exact Repair.positiveVarianceBlockBound_of_priced U gram H paid
    · exact Repair.positiveVarianceBlockBound_of_priced U gram H
        (Repair.pricedVarianceBlockBound_of_pairedProducts U gram H ao tilted paired)
    · exact Repair.positiveVarianceBlockBound_of_singletonExterior U gram H ao tilted exterior
    · exact Repair.positiveVarianceBlockBound_of_singletonExterior U gram H ao tilted
        (Repair.singletonExteriorBlockBound_of_fourFamilies U gram H families)
    · exact Repair.positiveVarianceBlockBound_of_singletonExterior U gram H ao tilted
        (Repair.singletonExteriorBlockBound_of_fourFamilies U gram H
          (Repair.fourFamilyExteriorBlockBound_of_separated U gram H
            (separate.elim id (Repair.PublishedMiddlePrice.separated_of_verified_charges U gram H _ anchor))))
  have matching := Repair.matchingBlockBound_of_positiveVariance U gram H positive
  have recovered := Repair.recoveredBlockSingletonBound_of_matching U gram H ao matching
  have tags := Repair.retainedTagBound_of_recoveredBlockSingleton U gram H recovered
  have joint := Repair.jointBound_of_retained_tags (hMR := hMR) (hFour := hFour) U S
    (Repair.blockRefinement_middle R) H tags
  obtain ⟨fixed,uniform⟩ := Repair.production_all_product_energies (hMR := hMR) (hFour := hFour) U S
    (Repair.blockRefinement_middle R) H
  exact bounds_of_selected_joint_price hW hMR hFour A I (Repair.refinementOfMiddle I R) P bmor anchor
    price close (jointAllocation_of_jointBound joint)
    (F.sharpFibreModels_of_children (ThetaOne.paperAtomMap_paperBlockOf_surjective PaperNumbers.paperCell) F.sharpSquareComparison)
    (F.fixedTerms_iff_product.mpr fixed) (F.uniformTerms_iff_product.mpr uniform)

theorem bounds_of_tame_curves_and_physical_estimates
    (curves : Target.MovingTrace.LiteratureCurves) (characters : DLK.OrdinaryCuspidalTable)
    (ao : Target.AhlgrenOno) (roots : MiddleRoot.IndividualLowerCoherentLayerEstimates) (upper : UpperPrime.HistoricalResidualBandInputs)
    (bmor : Target.BMOR)
    (hist : PaperNumbers.HistogramReplay.checkParts StagePrice.HistLogs.binWeight 30 5 = true)
    (physical : RemainingPhysicalEstimates curves.weil_and_movingRoot.1 curves.weil_and_movingRoot.2
      (character_estimates_of_literature curves characters).2.2
      ((operators_of_individual_lower_and_historical curves.weil_and_movingRoot.1 curves.weil_and_movingRoot.2
        (character_estimates_of_literature curves characters).2.2 ao roots upper).toSinglePin.toCollision.toOrbit.toReducedOperatorInputs.toOperatorInputs.withRows curves.weil_and_movingRoot.1).toPrimeLocalInputs.toReducedLocalInputs.toLocalInputs
      (StagePrice.anchorCharges_of_partition bmor
        (StagePrice.HistLogs.histogram_iff.mpr (PaperNumbers.HistogramReplay.check_after_thirty_parts.mp hist))
        StagePrice.Cells.certified)) :
    Target.SarkozyBound Target.epsPaper ∧ Target.SarkozyBound (1/100000) :=
  bounds_at_partition_charges curves.weil_and_movingRoot.1 curves.weil_and_movingRoot.2
    (character_estimates_of_literature curves characters).2.2 ao roots upper bmor
    (StagePrice.anchorCharges_of_partition bmor
      (StagePrice.HistLogs.histogram_iff.mpr (PaperNumbers.HistogramReplay.check_after_thirty_parts.mp hist))
      StagePrice.Cells.certified) _
    (jointTheta_lt_with_headroom _ (LedgerInputs.ledger_bounds LedgerInputs.publishedChannels_enclosed)
      (1-Sarkozy.closingCap) (by linarith)) physical

end Sarkozy.RecordInduction.Selected
