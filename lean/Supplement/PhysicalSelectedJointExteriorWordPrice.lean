module

public import Supplement.PhysicalSelectedJointExteriorSingleton

/-! The exact native variance price with its positive exterior retained on
the two symmetric singleton matching orientations. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.PaperFrame Sarkozy.DensityFibre
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.FourierArithmetic Sarkozy.Structured
  Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.OpsVariance Sarkozy.Variance
  Sarkozy.Functional Sarkozy.DensityChain2 Sarkozy.DensityChain Sarkozy.IndexSupport Sarkozy.FirstStagePaper
  Sarkozy.MiddleRecords Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityUpgrade
  Sarkozy.TheoremCBlock Sarkozy.PartVRecords Sarkozy.EnvelopeSteps Sarkozy.ClassInputsPaper ChosenMiddle

set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false

attribute [local irreducible] matchingWords

local notation "blocks" => paperAtomMap blockMap
local notation "Fₗ" => blockLift paperM0 blocks paperTail

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) {G : Refinement (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily}
  {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (I := (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily)
    (prefixOnly (I := U.toPrefix (hMR := hMR) (hFour := hFour) prices) G) d)

noncomputable def rawWordPrice (L : ℕ) (ω : Choice ((productionData H).CL.T L)) := monomial ((productionData H).CL.πt L) ω

/-- Keep the entire independent-half credit available at the reference,
together with all disjoint nonempty exterior Gram insertions. -/
noncomputable def exteriorWordPrice (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L)) :=
  varianceWordWithCredit U H L B ω (oldVarianceCredit U H L B ω+rawWordPrice U H L ω*exteriorVarianceCredit U H L B ω)

theorem exteriorWordPrice_le_priced (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L)) :
    exteriorWordPrice U H L B ω ≤ pricedVarianceWord U H L B ω := by
  let h := mul_nonneg (monomial_πt_nonneg (D:=productionData H) L ω) (exteriorVarianceCredit_nonneg U H L B ω)
  apply sub_le_sub_left
  exact max_le_max_left _ (sub_le_sub_right (le_add_of_nonneg_right h) _)

theorem exteriorWordPrice_eq_class (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L)) :
    exteriorWordPrice U H L B ω=wordBasePrice U H L B ω-
      max 0 (wordCreditWeight U H L ω*nativeOldEnergy U H L B (Choice.support ω) ω-
        wordCreditDebt U H L B ω+rawWordPrice U H L ω*exteriorVarianceCredit U H L B ω) := by
  apply congrArg (fun x : ℝ => wordBasePrice U H L B ω-max 0 x)
  simp only [oldVarianceCredit,wordCreditWeight,wordCreditDebt,wordCostScale]
  ring

/-- The complementary fold and paired allocations retain their earlier
prices. Only a selected symmetric matching singleton requests an exterior credit. -/
noncomputable def singletonExteriorWordEstimate (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L)) :=
  open Classical in if ω∈matchingWords U H L ∧ (Choice.support ω).card=1 then exteriorWordPrice U H L B ω
    else foldProductWordEstimate U H L B ω

theorem singletonExteriorWordEstimate_le_fold (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L)) :
    singletonExteriorWordEstimate U H L B ω ≤ foldProductWordEstimate U H L B ω := by
  classical
  unfold singletonExteriorWordEstimate
  split_ifs with h
  · rw [foldProductWordEstimate,ite_eq_right (mem_matchingWords U H (L:=L) (ω:=ω) h.1).2.2.1]
    exact exteriorWordPrice_le_priced U H L B ω
  · exact le_rfl

/-- The raw class coefficients have the same uniform cap as the restored
coefficients, with no division by the price of a selected tag. -/
theorem rawWordPrice_bounds (L : ℕ) (ω : Choice ((productionData H).CL.T L)) (hsel : IsSelection ω)
    (hw : NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω) :
    0 ≤ rawWordPrice U H L ω ∧ rawWordPrice U H L ω ≤ 2*(Real.exp (productionData H).CL.S*Real.cosh (productionData H).CL.A) := by
  classical
  let k := wordSpectralCap U H L ω
  let γ := rawWordPrice U H L ω
  have hγ : 0 ≤ γ := monomial_πt_nonneg (D:=productionData H) L ω
  have h := word_credit_coefficient_bounds U H L ω hw hsel
  have hs := (support_nonempty_iff ω).mpr hsel.1
  have hk : 0 ≤ k := by rw [show k=wordSpectralCap U H L ω from rfl,wordSpectralCap,dite_eq_left hs];exact le_max_left ..
  exact ⟨hγ,((le_div_iff₀ (sub_pos.mpr h.1)).mpr (by nlinarith only [mul_nonneg hγ hk] : γ*(1-k) ≤ γ)).trans h.2.2⟩

/-- Per-word comparison with the true signed Gram exterior on every
symmetric matching singleton. -/
theorem positiveVariancePrice_le_singletonExteriorWord (ao : Target.AhlgrenOno) (roots : TiltedPrimeRows) :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ ω : Choice ((productionData H).CL.T L),IsSelection ω → NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω →
        positiveVariancePrice U H L B ω ≤ singletonExteriorWordEstimate U H L B ω+remainder c L B) := by
  classical
  let credit L B ω := oldVarianceCredit U H L B ω+rawWordPrice U H L ω*exteriorVarianceCredit U H L B ω
  obtain ⟨a,ha,ht⟩ := positiveVariancePrice_le_withCredit U H credit (physical_old_and_exterior_credit U H)
  obtain ⟨b,hb,hu⟩ := positiveVariancePrice_le_priced U H
  obtain ⟨c,hc,hv⟩ := pricedVarianceWord_le_foldProduct U H ao roots
  refine ⟨a+(b+c),add_nonneg ha (add_nonneg hb hc),?_⟩
  filter_upwards [ht,hu,hv] with L hL uL vL
  intro C hC hi B hB hY ω hsel hw
  have hn (d : ℝ) (hd : 0 ≤ d) : 0 ≤ remainder d L B := mul_nonneg
    (mul_nonneg hd (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ _)
  rw [JointClosing.remainder_add]
  unfold singletonExteriorWordEstimate
  split_ifs
  · exact (hL C hC hi B hB hY ω hsel hw).trans (add_le_add le_rfl (le_add_of_nonneg_right (hn _ (add_nonneg hb hc))))
  · have h₁ := uL C hC hi B hB hY ω hsel hw
    have h₂ := vL C hC hi B hB hY ω hsel hw
    rw [JointClosing.remainder_add]
    linarith only [h₁,h₂,hn a ha]

theorem positiveVarianceLoss_le_singletonExteriorWords (ao : Target.AhlgrenOno) (roots : TiltedPrimeRows) :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      positiveVarianceLoss U H L B ≤ lossAtWordPrices U H L B (singletonExteriorWordEstimate U H L B)+remainder c L B) :=
  positiveVarianceLoss_le_withWordPrices U H _ (positiveVariancePrice_le_singletonExteriorWord U H ao roots)

theorem matchingWord_exterior (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L)) (hw : ω∈matchingWords U H L) :
    (if matchingWordLeft U H L ω then orientedExteriorSum U H L B (Choice.support ω) 0
      else orientedExteriorSum U H L B (Choice.support ω) 1) ≤ exteriorVarianceCredit U H L B ω := by
  classical
  have h := mem_matchingWords U H (L:=L) (ω:=ω) hw
  by_cases h0 : NativeMatchingOrientation U H L ω 0
  · simpa only [matchingWordLeft,h0,ite_true] using orientedExteriorSum_le U H L B ω h.2.1 h0
  · obtain ⟨j,hj⟩ := h.2.2.2
    have hn : j≠0 := fun e => h0 (e ▸ hj)
    have e : j=1 := by omega
    subst j
    simpa only [matchingWordLeft,h0,ite_false,Bool.false_eq_true] using orientedExteriorSum_le U H L B ω h.2.1 hj

theorem singletonExteriorEntry_le_free (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L)) :
    varianceEntry U H L B ω (singletonExteriorWordEstimate U H L B ω) ≤ oldFreeEntry U H L B ω :=
  varianceEntry_mono U H L B ω ((singletonExteriorWordEstimate_le_fold U H L B ω).trans (foldProductWordEstimate_le_free U H L B ω))

/-- The physical word, including the signed alternative when available, pays
the spectral debit and the singly exterior credit in the same truncation. -/
theorem singletonExteriorEntry_bounds (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L))
    (hm : ω∈matchingWords U H L) (hc : (Choice.support ω).card=1) :
    let s := matchingWordLeft U H L ω
    let X := Choice.support ω
    let f := varianceEntry U H L B ω (singletonExteriorWordEstimate U H L B ω)
    f ≤ wordBasePrice U H L B ω ∧ f ≤ wordBasePrice U H L B ω + wordCreditDebt U H L B ω-
      wordCreditWeight U H L ω*(if s then alignedMatchingEnergy U H L B X 0 else alignedMatchingEnergy U H L B X 1)-
      rawWordPrice U H L ω*(if s then orientedExteriorSum U H L B X 0 else orientedExteriorSum U H L B X 1) := by
  classical
  intro s X f
  have hw := (mem_matchingWords U H (L:=L) (ω:=ω) hm).2.1
  have hf : f ≤ exteriorWordPrice U H L B ω := by
    dsimp only [f,singletonExteriorWordEstimate]
    rw [ite_eq_left ⟨hm,hc⟩]
    exact varianceEntry_le U H L B ω hw _
  refine ⟨hf.trans ((exteriorWordPrice_le_priced U H L B ω).trans (pricedVarianceWord_le_base U H L B ω)),?_⟩
  have hp := exteriorWordPrice_eq_class U H L B ω
  rw [matchingWord_old U H L B ω hm] at hp
  have hwgt := monomial_πt_nonneg (D:=productionData H) L ω
  have he := mul_le_mul_of_nonneg_left (matchingWord_exterior U H L B ω hm) hwgt
  let u := wordCreditWeight U H L ω*(if s then alignedMatchingEnergy U H L B X 0 else alignedMatchingEnergy U H L B X 1)
  let v := rawWordPrice U H L ω*exteriorVarianceCredit U H L B ω
  let t := rawWordPrice U H L ω*(if s then orientedExteriorSum U H L B X 0 else orientedExteriorSum U H L B X 1)
  change t ≤ v at he
  change exteriorWordPrice U H L B ω=wordBasePrice U H L B ω-max 0 (u-wordCreditDebt U H L B ω+v) at hp
  change f ≤ wordBasePrice U H L B ω+wordCreditDebt U H L B ω-u-t
  linarith only [hf,hp,he,le_max_right 0 (u-wordCreditDebt U H L B ω+v)]

end Sarkozy.RecordInduction.Selected.Repair
