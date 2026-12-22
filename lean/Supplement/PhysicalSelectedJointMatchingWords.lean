module

public import Supplement.PhysicalSelectedJointProductAllocation
public import Supplement.PhysicalSelectedJointProductMatching
public import Supplement.PhysicalSelectedJointMatchingScalars

/-! The actual native matching classes at fixed support and parity.
Their old energies are those of the two common matching orientations,
and their weights use the original per-record monomials. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.PaperFrame Sarkozy.DensityFibre
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production
  Sarkozy.FourierArithmetic Sarkozy.Structured Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice
  Sarkozy.OpsVariance Sarkozy.Variance Sarkozy.Functional Sarkozy.DensityChain2 Sarkozy.DensityChain Sarkozy.IndexSupport
  Sarkozy.FirstStagePaper Sarkozy.MiddleRecords Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityUpgrade
  Sarkozy.TheoremCBlock Sarkozy.PartVRecords Sarkozy.EnvelopeSteps Sarkozy.ClassInputsPaper ChosenMiddle

set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false

local notation "blocks" => paperAtomMap blockMap
local notation "Fₗ" => blockLift paperM0 blocks paperTail
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) {G : Refinement (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily}
  {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (I := (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily)
    (prefixOnly (I := U.toPrefix (hMR := hMR) (hFour := hFour) prices) G) d)

def NativeMatchingOrientation (L : ℕ) (ω : Choice ((productionData H).CL.T L)) (j : Fin 2) : Prop :=
  ∀ a∈Choice.support ω,signedIntegral (nativeOldWeight U H L ω a)=middleProductMatching hW L j false a

theorem native_matching_energy (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L)) {j : Fin 2}
    (hj : NativeMatchingOrientation U H L ω j) :
    nativeOldEnergy U H L B (Choice.support ω) ω=alignedMatchingEnergy U H L B (Choice.support ω) j := by
  have h : recFam reservedCut ((productionData H).R.law paperTail L) (Choice.support ω) (Choice.support ω)
      (nativeOldWeight U H L ω) (envM (productionData H) L ω)=
      onBlocks (Choice.support ω) (middleProductMatching hW L j false) ((productionData H).R.law paperTail L) := by
    funext a
    by_cases ha : a∈Choice.support ω
    · simpa only [recFam,onBlocks,ha,ite_true] using hj a ha
    · simp only [recFam,onBlocks,ha,ite_false]
  rw [nativeOldEnergy,alignedMatchingEnergy,h]

/-- Native words available for a paired matching credit. The fold class
has priority in the event that two emitted laws coincide. -/
noncomputable def matchingWords (L : ℕ) : Finset (Choice ((productionData H).CL.T L)) :=
  open Classical in (univ.filter IsSelection).filter fun ω => NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω ∧
    (¬∃ j,NativeFoldOrientation U H L ω j) ∧ ∃ j,NativeMatchingOrientation U H L ω j

theorem mem_matchingWords {L : ℕ} {ω : Choice ((productionData H).CL.T L)} (h : ω∈matchingWords U H L) :
    IsSelection ω ∧ NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω ∧
    (¬∃ j,NativeFoldOrientation U H L ω j) ∧ ∃ j,NativeMatchingOrientation U H L ω j := by
  unfold matchingWords at h
  simp only [mem_filter,mem_univ,true_and] at h
  exact h

noncomputable def matchingWordLeft (L : ℕ) (ω : Choice ((productionData H).CL.T L)) : Bool :=
  open Classical in if NativeMatchingOrientation U H L ω 0 then true else false

theorem matchingWord_old (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L)) (h : ω∈matchingWords U H L) :
    nativeOldEnergy U H L B (Choice.support ω) ω =
      if matchingWordLeft U H L ω then alignedMatchingEnergy U H L B (Choice.support ω) 0
      else alignedMatchingEnergy U H L B (Choice.support ω) 1 := by
  classical
  by_cases h0 : NativeMatchingOrientation U H L ω 0
  · simpa only [matchingWordLeft,h0,ite_true] using native_matching_energy U H L B ω h0
  · unfold matchingWords at h
    simp only [mem_filter,mem_univ,true_and] at h
    obtain ⟨j,hj⟩ := h.2.2.2
    have hn : j≠0 := fun e => h0 (e ▸ hj)
    have e : j=1 := by omega
    subst j
    simpa only [matchingWordLeft,h0,ite_false,Bool.false_eq_true] using native_matching_energy U H L B ω hj

abbrev MatchingParityKey (L : ℕ) := Finset (ScaleAtom L) × (ScaleAtom L → Option ChangeType)

noncomputable def matchingParityKey (L : ℕ) (ω : Choice ((productionData H).CL.T L)) : MatchingParityKey L :=
  (Choice.support ω,fun a => (ω a).map Prod.snd)

noncomputable def matchingParityGroup (L : ℕ) (k : MatchingParityKey L) :=
  open Classical in (matchingWords U H L).filter (fun ω => matchingParityKey U H L ω=k)

noncomputable def matchingKeys (L : ℕ) :=
  open Classical in (matchingWords U H L).image (matchingParityKey U H L)

/-- Induction cost shared by the full envelope and the spectral correction. -/
noncomputable def wordCostScale (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L)) : ℝ :=
  ((1+scaleU blockScale M₀ Qc stageTau L)*(productionData H).Y L B)*monomial ((productionData H).CL.π L) ω

noncomputable def wordBasePrice (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L)) : ℝ :=
  wordCostScale U H L B ω*(productionData H).B

noncomputable def wordCreditWeight (L : ℕ) (ω : Choice ((productionData H).CL.T L)) : ℝ :=
  monomial ((productionData H).CL.πt L) ω/(1-wordSpectralCap U H L ω)

noncomputable def wordCreditDebt (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L)) : ℝ :=
  let k := wordSpectralCap U H L ω
  let x := wordCostScale U H L B ω
  k*x/(1-k)+x*(productionData H).GB.Rerr

theorem pricedVarianceWord_eq_class (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L)) :
    pricedVarianceWord U H L B ω=wordBasePrice U H L B ω-
      max 0 (wordCreditWeight U H L ω*nativeOldEnergy U H L B (Choice.support ω) ω-wordCreditDebt U H L B ω) := by
  apply congrArg (fun z : ℝ => wordBasePrice U H L B ω-max 0 z)
  simp only [oldVarianceCredit,wordCreditWeight,wordCreditDebt,wordCostScale]
  ring

theorem pricedVarianceWord_le_base (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L)) :
    pricedVarianceWord U H L B ω ≤ wordBasePrice U H L B ω := by
  rw [pricedVarianceWord_eq_class]
  exact sub_le_self _ (le_max_left ..)

def guardedEntry (forced native : Prop) [Decidable forced] [Decidable native] (raw price : ℝ) :=
  if forced then price else if native then min raw price else raw

private theorem guardedEntry_mono (forced native : Prop) [Decidable forced] [Decidable native]
    (raw : ℝ) {p q : ℝ} (h : p≤q) : guardedEntry forced native raw p≤guardedEntry forced native raw q := by
  unfold guardedEntry
  split_ifs <;> first | exact h | exact min_le_min le_rfl h | exact le_rfl

private theorem guardedEntry_le (forced native : Prop) [Decidable forced] [Decidable native]
    (raw price : ℝ) (hn : native) : guardedEntry forced native raw price≤price := by
  unfold guardedEntry
  split_ifs <;> first | exact le_rfl | exact min_le_right ..

/-- The signed alternative and the mandatory one-site convention of the
original per-word residual. -/
noncomputable def varianceEntry (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L)) (price : ℝ) :=
  open Classical in
  let D := productionData H
  let raw := -term (D.FS.lam L) (D.CL.ζ L) (Fₗ L B) ω
  guardedEntry (ω∈oneBlockVarianceWords U H L) (NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω) raw price

theorem varianceEntry_mono (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L)) {p q : ℝ} (h : p≤q) :
    varianceEntry U H L B ω p≤varianceEntry U H L B ω q := by
  classical
  unfold varianceEntry
  exact guardedEntry_mono _ _ _ h

theorem varianceEntry_le (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L))
    (hn : NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω) (p : ℝ) : varianceEntry U H L B ω p ≤ p := by
  classical
  unfold varianceEntry
  exact guardedEntry_le _ _ _ _ hn

/-- Free of old-energy integrals on every support. Unrestored native
assignments use their full positive diagonal price. -/
noncomputable def oldFreeWordPrice (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L)) : ℝ :=
  open Classical in if ∃ j,NativeFoldOrientation U H L ω j then variancePriceAt U H L B ω (alignedOldLower U H L B ω)
    else wordBasePrice U H L B ω

theorem foldProductWordEstimate_le_free (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L)) :
    foldProductWordEstimate U H L B ω≤oldFreeWordPrice U H L B ω := by
  classical
  unfold foldProductWordEstimate oldFreeWordPrice
  split_ifs <;> first | exact le_rfl | exact pricedVarianceWord_le_base ..

noncomputable def oldFreeEntry (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L)) :=
  varianceEntry U H L B ω (oldFreeWordPrice U H L B ω)

noncomputable def matchingPairCarry (L : ℕ) (B : Finset ℤ) (E : Finset (ScaleAtom L)) :=
  productRestoredPrice U H L B E 0+productRestoredPrice U H L B E 1-
    2*productMergeMass L E*productSelectionMain U H L B E

noncomputable def parityGroupPrice (L : ℕ) (B : Finset ℤ) (k : MatchingParityKey L) :=
  matchingClassPrice (matchingParityGroup U H L k) (matchingWordLeft U H L) (wordCreditWeight U H L)
    (wordBasePrice U H L B) (wordCreditDebt U H L B) (oldFreeEntry U H L B)
    (matchingPairCarry U H L B k.1) (productOrbitMain U H L B k.1)

end Sarkozy.RecordInduction.Selected.Repair
