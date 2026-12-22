module

public import Supplement.PhysicalSelectedJointProductRestoration
public import Supplement.PhysicalSelectedJointWordEstimates

/-! The variance allocation with its positive old-energy integral eliminated
on every support made of equal-orientation fold rows. Other native words
retain their physical price. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.PaperFrame Sarkozy.DensityFibre
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production
  Sarkozy.FourierArithmetic Sarkozy.Structured Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice
  Sarkozy.OpsVariance Sarkozy.Variance Sarkozy.Functional Sarkozy.DensityChain2 Sarkozy.DensityChain Sarkozy.IndexSupport
  Sarkozy.FirstStagePaper Sarkozy.MiddleRecords Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityUpgrade
  Sarkozy.TheoremCBlock Sarkozy.PartVRecords Sarkozy.EnvelopeSteps Sarkozy.ClassInputsPaper ChosenMiddle
open scoped Topology

set_option synthInstance.maxSize 1024

local notation "blocks" => paperAtomMap blockMap

namespace ChosenMiddle

private theorem component_nonneg (w : Target.Weil) (L : ℕ) (a : ScaleAtom L) : 0 ≤ mass (middleFactor w L false a) := by
  rcases a with (q|b)|j
  · exact le_rfl
  · cases hs : blockSite b with
    | inl i => simpa only [middleFactor,hs,Bool.false_eq_true,ite_false] using (physical_nonroot_mass_pos i (blockNonempty w b)).le
    | inr k => simp only [middleFactor,hs];exact le_rfl
  · exact le_rfl

/-- A scale-independent bound for the root excess mass on all subsets of
the fixed middle blocks. -/
noncomputable def rootMassCap (w : Target.Weil) := ∏ a : PaperAtom Blk,(1+mass (middleFactor w 0 false (.inl a)))

theorem rootMassCap_pos (w : Target.Weil) : 0<rootMassCap w :=
  prod_pos (fun a _ => by linarith only [component_nonneg w 0 (.inl a)])

theorem productExcessMass_le_cap (w : Target.Weil) (L : ℕ) (E : Finset (ScaleAtom L)) :
    2*productExcessMass w L E+1 ≤ 2*rootMassCap w := by
  classical
  have hcap : (∏ a : ScaleAtom L,(1+mass (middleFactor w L false a)))=rootMassCap w := by
    change (∏ a : (PaperAtom Blk) ⊕ (PaperJt L),(1+mass (middleFactor w L false a)))=_
    rw [Fintype.prod_sum_type]
    have htail : (∏ a : PaperJt L,(1+mass (middleFactor w L false (.inr a)))) = 1 :=
      prod_eq_one (fun a _ => by change (1:ℝ)+0=1;ring)
    rw [htail,mul_one]
    unfold rootMassCap
    apply prod_congr rfl
    rintro (q|b) _
    · rfl
    · rfl
  have h := prod_le_prod_of_subset_of_one_le₀ (f:=fun a => 1+mass (middleFactor w L false a)) (subset_univ E)
    (fun a _ => add_nonneg zero_le_one (component_nonneg ..)) (fun a _ _ => le_add_of_nonneg_right (component_nonneg ..))
  rw [hcap] at h
  unfold productExcessMass
  linarith

end ChosenMiddle

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) {G : Refinement (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily}
  {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (I := (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily)
    (prefixOnly (I := U.toPrefix (hMR := hMR) (hFour := hFour) prices) G) d)

/-- Every occupied site of a native variance word comes from a chosen middle
cell, with its actual old fold or matching. -/
theorem native_middle_rows (L : ℕ) (ω : Choice ((productionData H).CL.T L))
    (hw : NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω) (a : ScaleAtom L) (ha : a∈Choice.support ω) :
    ∃ (b : Blk) (i : Fin 33),a=.inl (.inr b) ∧ blockSite b=.inl i ∧
      let m := nativeOldWeight U H L ω (.inl (.inr b))
      (∃ j,m=oldFoldRow hW b j) ∨ (∃ j,m=oldMatchingRow hW b j) := by
  obtain ⟨t,e,ht⟩ := exists_of_mem_support (D:=productionData H) ω ha
  have hkey := hw a t e ht
  obtain ⟨b,rfl⟩ := native_variance_block (hMR:=hMR) (hFour:=hFour) U L a t hkey
  obtain ⟨⟨i,hs⟩,hh⟩ := (physicalBlockVariancePool (hMR:=hMR) (hFour:=hFour) U L b).property t hkey
  refine ⟨b,i,rfl,hs,?_⟩
  rw [nativeOldWeight,ht,Option.elim_some]
  exact hh

theorem native_middle_support (L : ℕ) (ω : Choice ((productionData H).CL.T L))
    (hw : NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω) : MiddleSupport (Choice.support ω) := by
  intro a ha
  obtain ⟨b,i,rfl,hs,_⟩ := native_middle_rows U H L ω hw a ha
  exact ⟨b,i,rfl,hs⟩

def NativeFoldOrientation (L : ℕ) (ω : Choice ((productionData H).CL.T L)) (j : Fin 2) : Prop :=
  ∀ a∈Choice.support ω,signedIntegral (nativeOldWeight U H L ω a)=middleProductFold hW L j a

/-- Physical identification of the energy in the variance price with the
restored homogeneous fold on this support. -/
theorem native_fold_energy (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L)) {j : Fin 2}
    (hj : NativeFoldOrientation U H L ω j) :
    nativeOldEnergy U H L B (Choice.support ω) ω=alignedFoldEnergy U H L B (Choice.support ω) j := by
  have h : recFam reservedCut ((productionData H).R.law paperTail L) (Choice.support ω) (Choice.support ω)
      (nativeOldWeight U H L ω) (envM (productionData H) L ω)=
      onBlocks (Choice.support ω) (middleProductFold hW L j) ((productionData H).R.law paperTail L) := by
    funext a
    by_cases ha : a∈Choice.support ω
    · simpa only [recFam,onBlocks,ha,ite_true] using hj a ha
    · simp only [recFam,onBlocks,ha,ite_false]
  rw [nativeOldEnergy,alignedFoldEnergy,h]

noncomputable def alignedOldLower (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L)) : ℝ :=
  open Classical in if h : ∃ j,NativeFoldOrientation U H L ω j then productRestoredPrice U H L B (Choice.support ω) h.choose else 0

private theorem aligned_old_lower (ao : Target.AhlgrenOno) (roots : TiltedPrimeRows) :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (ω : Choice ((productionData H).CL.T L)),NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω →
        (Choice.support ω).Nonempty ∧ (∃ j,NativeFoldOrientation U H L ω j) →
        alignedOldLower U H L B ω ≤ nativeOldEnergy U H L B (Choice.support ω) ω+
          c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B) := by
  classical
  obtain ⟨c,hc,ht⟩ := physical_product_fold_restoration U H ao roots
  let K := 2*rootMassCap hW
  refine ⟨K*c,mul_nonneg (mul_nonneg (by norm_num) (rootMassCap_pos hW).le) hc,?_⟩
  filter_upwards [ht] with L hL
  intro C hC hi B hB hY ω hw h
  obtain ⟨he,hor⟩ := h
  rw [alignedOldLower,dite_eq_left hor,native_fold_energy U H L B ω hor.choose_spec]
  have pf := hL C hC hi B hB hY (Choice.support ω) he (native_middle_support U H L ω hw) hor.choose
  apply pf.trans
  apply add_le_add le_rfl
  have hδ : 0≤c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B :=
    mul_nonneg (mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ _)
  exact (mul_le_mul_of_nonneg_right (productExcessMass_le_cap hW L (Choice.support ω)) hδ).trans_eq (by dsimp only [K];ring)

/-- The homogeneous folds of arbitrary degree use explicit restoration,
with the original per-word variance bound for the other physical records. -/
noncomputable def foldProductWordEstimate (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L)) : ℝ :=
  open Classical in if ∃ j,NativeFoldOrientation U H L ω j then variancePriceAt U H L B ω (alignedOldLower U H L B ω)
    else pricedVarianceWord U H L B ω

/-- Uniform per-word restoration on each aligned fold, with the exact
physical credit retained on every other word. -/
theorem pricedVarianceWord_le_foldProduct (ao : Target.AhlgrenOno) (roots : TiltedPrimeRows) :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ ω : Choice ((productionData H).CL.T L),IsSelection ω → NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω →
        pricedVarianceWord U H L B ω ≤ foldProductWordEstimate U H L B ω+remainder c L B) := by
  classical
  obtain ⟨c,hc,ht⟩ := pricedVarianceWord_le_of_restored U H
    (fun L ω => (Choice.support ω).Nonempty ∧ ∃ j,NativeFoldOrientation U H L ω j)
    (alignedOldLower U H) (aligned_old_lower U H ao roots)
  refine ⟨c,hc,?_⟩
  filter_upwards [ht] with L hL
  intro C hC hi B hB hY ω hsel hw
  by_cases hh : ∃j,NativeFoldOrientation U H L ω j
  · simpa only [foldProductWordEstimate,hh,ite_true] using
      hL C hC hi B hB hY ω hw ⟨(support_nonempty_iff ω).mpr hsel.1,hh⟩ hsel
  · rw [foldProductWordEstimate,ite_eq_right hh]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ _))

theorem estimated_fold_product_loss (ao : Target.AhlgrenOno) (roots : TiltedPrimeRows) :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      pricedVarianceLoss U H L B ≤ estimatedVarianceLoss U H L B (foldProductWordEstimate U H L B)+remainder c L B) :=
  pricedVarianceLoss_le_estimate U H (foldProductWordEstimate U H) (pricedVarianceWord_le_foldProduct U H ao roots)

section Final

variable (g : FoldGrams hW A)
local notation "Native" => signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)
variable (K : ComplementBounds (prefixOnly (blockRefinement (refinementOfMiddle
  (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
  (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g))))) d)

/-- An endpoint allocation with all homogeneous fold old-energy integrals
removed and either the exact or the certified spectral matching mean. -/
def FoldProductVarianceBlockBound (spectral : Bool) (h : ℝ) : Prop :=
  let P := transferSingletonBounds U g (blockRefinement_middle Native) K
  EstimatedVarianceAllocation U P (foldProductWordEstimate U P)
    (if spectral then spectralMatchingCredit U g P else matchingMeanCredit U g P) h

theorem pricedVarianceBlockBound_of_foldProduct (ao : Target.AhlgrenOno) (roots : TiltedPrimeRows)
    {spectral : Bool} {h : ℝ} (hb : FoldProductVarianceBlockBound U g K spectral h) : PricedVarianceBlockBound U g K h := by
  let P := transferSingletonBounds U g (blockRefinement_middle Native) K
  have hz := estimated_fold_product_loss U P ao roots
  cases spectral
  · exact pricedVarianceAllocation_of_estimated U P _ _ hb hz
  · exact pricedVarianceBlockBound_of_spectral U g K roots (pricedVarianceAllocation_of_estimated U P _ _ hb hz)

end Final
end Sarkozy.RecordInduction.Selected.Repair
