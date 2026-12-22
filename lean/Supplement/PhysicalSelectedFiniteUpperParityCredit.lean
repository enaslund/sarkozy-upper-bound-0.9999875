module

public import Supplement.PhysicalSelectedFiniteUpperAllocation
public import Supplement.PhysicalSelectedFiniteUpperMixedWords
public import Supplement.PhysicalSelectedJointMeanCoefficients

/-! The parity-dependent mixed upper and middle allocation of §24a on
the selected physical laws, before positive series completion. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Finset Function Sarkozy.Allocation Sarkozy.ClassData Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production Sarkozy.Structured Sarkozy.Comparison
  Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.OpsVariance Sarkozy.Variance
  Sarkozy.Functional Sarkozy.IndexSupport Sarkozy.DensityChain2 Sarkozy.FourierArithmetic
  Sarkozy.FirstStagePaper Sarkozy.TheoremCBlock Sarkozy.PartVRecords Sarkozy.MiddleRefinement ChosenMiddle

set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false

local notation "blocks" => paperAtomMap blockMap
local notation "AtomLaw" => TheoremCBlock.AtomMeasure paperM0 blocks paperTail
local notation "Fₗ" => blockLift paperM0 blocks paperTail

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A) {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

/-- For a fixed upper word and middle pattern, hold every unchanged upper
diagonal fixed while summing the pool of matching letters at middle sites. -/
noncomputable def mixedCoarse (left : Bool) (L : ℕ) (ω : Choice ((productionData H).CL.T L))
    (a : ScaleAtom L) (c : MeanSupport.Coarse) : AtomLaw L a :=
  if c=.inactive then outside H L ω a else meanCoarseRecord U g H left L a c

noncomputable def mixedEnergy (left : Bool) (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L))
    (σ : ScaleAtom L → MeanSupport.Coarse) :=
  diagonalIntegral (tensorLaw fun a => mixedCoarse U g H left L ω a (σ a)) (Fₗ L B)

private theorem mixedEnergy_nonneg (left : Bool) (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L))
    (σ : ScaleAtom L → MeanSupport.Coarse) : 0 ≤ mixedEnergy U g H left L B ω σ := by
  apply energy_nonneg_of_positive reservedCut
  intro a
  cases he : σ a with
  | inactive => exact outside_positive H L ω a
  | generic => exact selectedMeanLetter_pos U g H true left L a .gpol
  | fold => exact selectedMeanLetter_pos U g H true left L a .fold
  | matching =>
    change reservedCut.Positive (meanMatchingUnit hW L a)
    rcases a with (q|b)|j
    · exact Variance.positive_zero _
    · cases hs : blockSite b with
      | inr i => simpa only [meanMatchingUnit,hs] using (Variance.positive_zero (Y:=PartV.BlockLabel (primes b)) reservedCut)
      | inl i =>
        simp only [meanMatchingUnit,hs]
        exact ReflectionCut.Positive.sum _ fun j _ => (jointFrame b i (blockNonempty hW b)).diag_positive .S j
    · exact Variance.positive_zero _

/-- The factor ∏(β+α) uses all available tags of the given genuine physical
fibre; restricting to empty Q gives ∏β on the same upper and fold diagonals. -/
theorem mixed_fibre (left : Bool) (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L))
    (f : ScaleAtom L → Bool) (hm : MiddleSupport (activeMask f)) (σ : ScaleAtom L → MeanSupport.Coarse)
    (fit : MeanSupport.Fits f σ) (emptyQ : Bool) :
    MeanSupport.fibreSum (outside H L ω) (selectedMeanLetter U g H true left L) f σ emptyQ (Fₗ L B)=
      meanMatchingProduct hW L σ emptyQ*mixedEnergy U g H left L B ω σ := by
  classical
  let p := selectedMeanLetter U g H true left L
  let μ := outside H L ω
  let co (a : ScaleAtom L) := if σ a=.matching then (meanMatchingResources hW L a).2+(if emptyQ then 0 else (meanMatchingResources hW L a).1) else 1
  let M (a : ScaleAtom L) := mixedCoarse U g H left L ω a (σ a)
  have s (a) : (∑ t∈univ.filter (MeanSupport.room f σ emptyQ a),MeanSupport.letterAt μ p f a t)=co a • M a := by
    rw [MeanSupport.sum_room μ p f σ fit emptyQ a]
    cases he : σ a with
    | inactive | generic | fold => simp only [co,M,he,reduceCtorEq,ite_false,one_smul];rfl
    | matching =>
      have hf : f a=true := by
        cases hh : f a with
        | false => exact False.elim (MeanSupport.Coarse.noConfusion (he.symm.trans ((fit a).mpr hh)))
        | true => rfl
      obtain ⟨b,i,rfl,hs⟩ := hm a (mem_filter.mpr ⟨mem_univ _,hf⟩)
      let hn := blockNonempty hW b
      let α := (matchingResources b i hn).1
      let β := (matchingResources b i hn).2
      let unit := jointMatchingDiag b i hn univ
      have eq := mean_invariant_matching hW b i
      change actualMeanLetter hW b i .eadd+actualMeanLetter hW b i .hdiag=β • unit at eq
      simp only [p,selectedMeanLetter,hs,ite_true,co,M,he,mixedCoarse,reduceCtorEq,ite_false,meanCoarseRecord,meanMatchingUnit,meanMatchingResources]
      change actualMeanLetter hW b i .eadd+actualMeanLetter hW b i .hdiag+(if emptyQ then 0 else α • unit)=
        (β+(if emptyQ then 0 else α)) • unit
      rw [eq,add_smul]
      cases emptyQ <;> simp
  rw [MeanSupport.fibre_eq]
  change diagonalIntegral (tensorLaw (fun a => ∑ t∈univ.filter (MeanSupport.room f σ emptyQ a),MeanSupport.letterAt μ p f a t)) _=_
  rw [funext s,tensorLaw_smul]
  rfl

/-- If the upper skew parity agrees with the middle fold parity, use the
whole invariant background. Otherwise book one matching position with the
multiaffine singleton weight. Improved constants are confined to pure
backgrounds in their checked finite ranges. -/
noncomputable def parityCoefficient (w : Target.Weil) {L : ℕ} (skews : ℕ) (f : ScaleAtom L → Bool)
    (σ : ScaleAtom L → MeanSupport.Coarse) : ℝ := open Classical in
  let n := (matchingMask σ).card
  let B := meanMatchingProduct w L σ true
  let pure := MeanSupport.coarseCount f σ .generic = 0
  if Even (skews + MeanSupport.coarseCount f σ .fold) then
    (if pure ∧ n≤10 then (rhoQ:ℝ)^n else 1)*B
  else
    B*((if pure ∧ 1≤n ∧ n≤9 then (zetaQ n:ℝ) else (zeta0:ℝ))*firstSum (relativeMatching w σ))

private theorem parityCoefficient_le (w : Target.Weil) {L : ℕ} (skews : ℕ) (f : ScaleAtom L → Bool)
    (hm : MiddleSupport (activeMask f)) (σ : ScaleAtom L → MeanSupport.Coarse) (fit : MeanSupport.Fits f σ) :
    parityCoefficient w skews f σ ≤ meanMatchingProduct w L σ false := by
  obtain ⟨hB,_,hζ,_,hζ',hρ⟩ := physical_matching_coefficients w f hm σ fit
  dsimp only [parityCoefficient]
  by_cases same : Even (skews + MeanSupport.coarseCount f σ .fold)
  · rw [ite_eq_left same]
    split_ifs
    · exact hρ
    · exact (mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num [rhoQ,ratioR] : 1≤(rhoQ:ℝ))) hB).trans hρ
  · rw [ite_eq_right same]
    split_ifs with h
    · exact hζ' h.2.1 h.2.2
    · exact hζ

noncomputable def parityFibre (left : Bool) (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L))
    (f : ScaleAtom L → Bool) (σ : ScaleAtom L → MeanSupport.Coarse) : ℝ := open Classical in
  if MeanSupport.Fits f σ then parityCoefficient hW ω.skewCount f σ * mixedEnergy U g H left L B ω σ else 0

private theorem value_nonneg {J : Type} [Fintype J] [DecidableEq J] {X : J → Type}
    [∀ a,Fintype (X a)] [∀ a,DecidableEq (X a)]
    (μ : ∀ a,SlotMeasure (X a)) (p : ∀ a,MeanLetter → SlotMeasure (X a)) (f : J → Bool) (τ : J → MeanLetter)
    (F : (∀ a,X a) → ℝ) (hμ : ∀ a,reservedCut.Positive (μ a)) (hp : ∀ a t,reservedCut.Positive (p a t)) :
    0 ≤ MeanSupport.value μ p f τ F := by
  apply energy_nonneg_of_positive reservedCut
  intro a
  unfold MeanSupport.letterAt
  split_ifs <;> first | exact hp a _ | exact hμ a | exact Variance.positive_zero _

private theorem fibres_total {J : Type} [Fintype J] [DecidableEq J] {X : J → Type}
    [∀ a,Fintype (X a)] [∀ a,DecidableEq (X a)]
    (μ : ∀ a,SlotMeasure (X a)) (p : ∀ a,MeanLetter → SlotMeasure (X a)) (f : J → Bool) (F : (∀ a,X a) → ℝ) :
    (∑ σ,MeanSupport.fibreSum μ p f σ false F) = ∑ τ,MeanSupport.value μ p f τ F := by
  classical
  have h (σ : J → MeanSupport.Coarse) : (univ.filter fun τ : J → MeanLetter => ∀ a,MeanSupport.room f σ false a (τ a))
      = univ.filter fun τ => MeanSupport.visible f τ=σ := by
    ext τ
    simp only [mem_filter,mem_univ,true_and,MeanSupport.room,Bool.false_eq_true,false_implies,and_true]
    exact funext_iff.symm
  simp only [MeanSupport.fibreSum,h]
  exact sum_fiberwise_of_maps_to (s:=univ) (t:=(univ : Finset (J → MeanSupport.Coarse))) (g:=MeanSupport.visible f)
    (fun _ _ => mem_univ _) _

private theorem middle_mask {L : ℕ} {f : ScaleAtom L → Bool} (hf : ∀ a,f a=true → a∈middleSites L) :
    MiddleSupport (activeMask f) := by
  intro a ha
  have ha' : f a=true := (mem_filter.mp (show a ∈ univ.filter fun a => f a=true from ha)).2
  have hmem : a ∈ middleSites L := hf a ha'
  obtain ⟨hb,hu⟩ := mem_sdiff.mp (show a∈blockSites L \ sites L by simpa only [middleSites] using hmem)
  obtain ⟨b,_,rfl⟩ := mem_map.mp (show a∈univ.map (blockEmbedding L) by simpa only [blockSites] using hb)
  cases hs : blockSite b with
  | inl i => exact ⟨b,i,rfl,hs⟩
  | inr i =>
    let u : UpperPrice.UpperBlock := ⟨i,b,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
    have h : blockEmbedding L b ∈ univ.map (upperAtom L) := mem_map.mpr ⟨u,mem_univ _,rfl⟩
    exact False.elim (hu (by simpa only [sites] using h))

/-- This sum uses each nonempty upper word, each middle support, and each
coarse letter pattern once, preserving the chosen side and upper orientation. -/
noncomputable def parityCredit (left : Bool) (L : ℕ) (B : Finset ℤ) :=
  ∑ ω ∈ words H L, ∑ f ∈ masks (middleSites L), ∑ σ,parityFibre U g H left L B ω f σ

/-- The manuscript's even/odd upper allocation is covered by the retained
physical mean, simultaneously over all positions and both finite and tail degrees. -/
theorem parityCredit_le (left : Bool) (L : ℕ) (B : Finset ℤ) :
    parityCredit U g H left L B ≤ retainedUpper H true left L B := by
  classical
  rw [retainedUpper_mixed_words,parityCredit]
  apply sum_le_sum
  intro ω _
  apply sum_le_sum
  intro f hf
  simp only [masks,mem_filter,mem_univ,true_and] at hf
  have hm := middle_mask (L:=L) (f:=f) hf
  let μ := outside H L ω
  let p := selectedMeanLetter U g H true left L
  let q := selectedMeanLetter U g H false left L
  have hμ := outside_positive H L ω
  have hp := selectedMeanLetter_pos U g H true left L
  calc
    _ ≤ ∑ σ, MeanSupport.fibreSum μ p f σ false (Fₗ L B) := by
      apply sum_le_sum
      intro σ _
      by_cases fit : MeanSupport.Fits f σ
      · rw [parityFibre,ite_eq_left fit,mixed_fibre U g H left L B ω f hm σ fit false]
        exact mul_le_mul_of_nonneg_right (parityCoefficient_le hW _ f hm σ fit) (mixedEnergy_nonneg U g H left L B ω σ)
      · rw [parityFibre,ite_eq_right fit]
        exact sum_nonneg fun τ _ => value_nonneg μ p f τ _ hμ hp
    _ = ∑ τ,MeanSupport.value μ p f τ (Fₗ L B) := fibres_total μ p f _
    _ ≤ ∑ τ,MeanSupport.value μ q f τ (Fₗ L B) :=
      sum_le_sum fun τ _ => MeanSupport.value_mono μ p q hμ hp (selectedMeanLetter_order U g H left L) f τ _
    _ = _ := MeanSupport.total μ (retainedSiteIncrement H left L) q (selectedMeanLetter_sum U g H left L) f _

/-- After the upper Gram conversion, price the empty-upper part and the
remaining signed comparison against the proved, parity-resolved diagonal
allocation. Both mean sides contribute their respective matching words. -/
noncomputable def parityResidual (L : ℕ) (B : Finset ℤ) :=
  63 * (energyFirst (productionData H).FS.lam Fₗ L B - baseEnergy H .comparison L B) -
    (baseEnergy H .left L B + baseEnergy H .right L B)/2 - 63 * changedEnergy H .comparison L B -
    (parityCredit U g H true L B + parityCredit U g H false L B)/2 +
    (1+scaleU blockScale (modulus paperPr paperH)
      (cliqueConstant paperM0 paperEP) stageTau L)*(productionData H).Y L B*(64*0.0000000708195)

theorem positiveResidual_le_parityResidual
    (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
      (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) LedgerInputs.publishedChannels)
    (L : ℕ) (B : Finset ℤ) :
    positiveResidual U (sideInputs hW A g) H L B ≤ parityResidual U g H L B := by
  unfold positiveResidual parityResidual
  linarith only [parityCredit_le U g H true L B,parityCredit_le U g H false L B]

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
