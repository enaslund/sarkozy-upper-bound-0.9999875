import Lake
open Lake DSL

package sarkozy where
  version := v!"0.1.0"
  fixedToolchain := true
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`warningAsError, true⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
    "c55e6e786f49471c72fbddbec5415808896aec1e"

@[default_target] lean_lib Sarkozy where
  globs := #[.andSubmodules `Sarkozy]

input_file closingInputs where
  path := ".." / "certificates" / "root_caps" / "data" / "closing_inputs.json"
  text := true

input_file upperBandRows where
  path := ".." / "certificates" / "root_caps" / "data" / "bands.txt"
  text := true

input_file upperPrimeAnchors where
  path := ".." / "certificates" / "high_roots" / "data" / "route_a.json"
  text := true

@[default_target] lean_lib Supplement where
  globs := #[.andSubmodules `Supplement]
  needs := #[closingInputs, upperBandRows]

lean_lib PrimeCertificates where
  roots := #[`PrimeCertificates.UpperBands]
  needs := #[upperBandRows, upperPrimeAnchors]

input_file historicalAnchors where
  path := ".." / "certificates" / "root_caps" / "data" / "anchors.json"
  text := true

input_file ll20WitnessFactors where
  path := ".." / "certificates" / "root_caps" / "data" / "LL20_factors.txt"
  text := true

input_file ll22WitnessFactors where
  path := ".." / "certificates" / "root_caps" / "data" / "LL22_factors.txt"
  text := true

input_file ll20WitnessSums where
  path := ".." / "certificates" / "root_caps" / "data" / "LL20_sums.json"
  text := true

input_file ll22WitnessSums where
  path := ".." / "certificates" / "root_caps" / "data" / "LL22_sums.json"
  text := true

input_file ll20HighFactors where
  path := ".." / "certificates" / "high_roots" / "data" / "LL20_factors.txt"
  text := true

input_file ll22HighFactors where
  path := ".." / "certificates" / "high_roots" / "data" / "LL22_factors.txt"
  text := true

input_file ll20HighSums where
  path := ".." / "certificates" / "high_roots" / "data" / "LL20_sums.json"
  text := true

input_file ll22HighSums where
  path := ".." / "certificates" / "high_roots" / "data" / "LL22_sums.json"
  text := true

/-- Rebuild the readers when the certificate they embed changes. -/
lean_lib HistoricalAnchorRows where
  roots := #[`Supplement.AnchorPrice]
  needs := #[historicalAnchors, ll20WitnessFactors, ll22WitnessFactors]

lean_lib HistoricalNativeRows where
  roots := #[`Supplement.HistoricalNativeBases]
  needs := #[ll20WitnessFactors, ll22WitnessFactors, ll20HighFactors, ll22HighFactors]

lean_exe historicalProfiles where
  root := `HistoricalNativeCli

lean_lib HistoricalRootSums where
  roots := #[`Sarkozy.UpperCapsPaper.HistoricalSums]
  needs := #[historicalAnchors, ll20WitnessSums, ll22WitnessSums]

lean_lib HistoricalHighRows where
  roots := #[`Supplement.SelectedUpperRootHistoricalHighData]
  needs := #[ll20HighFactors, ll22HighFactors, ll20HighSums, ll22HighSums]

lean_lib HistoricalFirstRowRegression where
  roots := #[`Supplement.SelectedUpperRootHistoricalFirstRowRegression]
  needs := #[historicalAnchors]

lean_lib Challenge

lean_lib Solution

lean_lib ClosingChallenge

lean_lib ClosingSolution

/-- The independent Section 15 solution uses no external numerical files. -/
lean_lib ProjectiveFourCycle where
  roots := #[`Supplement.FourCycleIncidenceEval, `Supplement.FourCycleIncidenceMoments,
    `Supplement.FourCycleIncidenceGram, `Supplement.FourCycleIncidenceEnergy,
    `Supplement.FourCycleIncidenceSplit, `Supplement.FourCycleIncidenceConstant,
    `Supplement.FourCycleElementary]

lean_lib FourCycleChallenge

lean_lib FourCycleSolution
