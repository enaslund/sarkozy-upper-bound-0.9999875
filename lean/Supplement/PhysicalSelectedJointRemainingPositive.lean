module

public import Supplement.PhysicalSelectedJointSingletonCoefficient

/-! The unpriced singletons and multisite mean terms remaining after the
middle singleton extraction have favorable sign on the actual test set. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.Structured Sarkozy.TheoremC Sarkozy.BracketEnergy
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.PaperFrame Sarkozy.FourierArithmetic
  Sarkozy.Functional Sarkozy.DensityChain Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper
  Sarkozy.Comparison Sarkozy.DensityFibre Sarkozy.RecordInduction.Production
  Sarkozy.EnvelopesPaper ChosenMiddle
set_option synthInstance.maxSize 1024
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

local notation "Fₗ" => blockLift paperM0 (paperAtomMap blockMap) paperTail
variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A) {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

private theorem allocated_nonneg (left : Bool) (L : ℕ) (B : Finset ℤ) (f : ScaleAtom L → Bool)
    (c : MeanSupport.Family) : 0 ≤ allocatedMeanFamily U g H left L B f c := by
  unfold allocatedMeanFamily
  rw [←MeanSupport.assigned_sum]
  apply sum_nonneg
  intro σ _
  exact MeanSupport.assigned_nonneg _ _ (fun a => (productionData H).law_positive (Or.inr (Or.inr rfl)) L a)
    (selectedMeanLetter_pos U g H _ left L) f σ (Fₗ L B) c

private theorem fibre_nonneg (left : Bool) (L : ℕ) (B : Finset ℤ) (f : ScaleAtom L → Bool)
    (σ : ScaleAtom L → MeanSupport.Coarse) (c : MeanSupport.Family) :
    0 ≤ bookedMeanFibre U g H left L B f σ c := by
  classical
  have hp := MeanSupport.assigned_nonneg _ _ (fun a => (productionData H).law_positive (Or.inr (Or.inr rfl)) L a)
    (selectedMeanLetter_pos U g H true left L) f σ (Fₗ L B) c
  unfold bookedMeanFibre
  split_ifs with hm hq fold
  · obtain ⟨rfl,hk,hn⟩ := hq
    rw [MeanSupport.matching_assigned _ _ _ _ hm.2 hk hn,
      physical_matching_fibre U g H left L B f hm.1 σ hm.2 false,
      physical_matching_fibre U g H left L B f hm.1 σ hm.2 true,←sub_mul] at hp
    exact hp
  · rw [MeanSupport.full_assigned _ _ _ _ hm.2 _ c fold,
      physical_matching_fibre U g H left L B f hm.1 σ hm.2 false] at hp
    exact hp
  · exact le_rfl
  · exact le_rfl

theorem commonMeanCarry_nonneg (left : Bool) (L : ℕ) (B : Finset ℤ) (f : ScaleAtom L → Bool) :
    0 ≤ commonMeanCarry U g H left L B f := by
  classical
  unfold commonMeanCarry
  split_ifs with mid
  · exact allocated_nonneg U g H left L B f _
  · apply sum_nonneg
    intro c _
    cases c with
    | alpha =>
      change 0 ≤ polarizedMeanPrice U g H left L B f
      unfold polarizedMeanPrice
      exact (ite_eq_right mid).symm ▸ allocated_nonneg U g H left L B f .alpha
    | residual => exact allocated_nonneg U g H left L B f _
    | matching | odd | even => exact sum_nonneg fun σ _ => fibre_nonneg U g H left L B f σ _

/-- All remaining terms have favorable sign in the normalized signed
comparison. The estimate holds for every test set and stage. -/
theorem otherRemainingMean_nonneg (left : Bool) (L : ℕ) (B : Finset ℤ) :
    0 ≤ otherRemainingMean U g H left L B := by
  classical
  unfold otherRemainingMean
  refine add_nonneg (sum_nonneg ?_) (sum_nonneg fun f _ => commonMeanCarry_nonneg U g H left L B f)
  intro a _
  split_ifs with mid
  · exact le_rfl
  have hp := selectedMeanLetter_pos U g H false left L a .other
  have pos : reservedCut.Positive (retainedSiteIncrement H left L a) := by
    rcases a with (q|b)|j
    · simpa only [selectedMeanLetter,atOther,ite_true] using hp
    · cases hs : blockSite b with
      | inl i => simp [jointSite,hs] at mid
      | inr i => simpa only [selectedMeanLetter,hs,atOther,ite_true] using hp
    · simpa only [selectedMeanLetter,atOther,ite_true] using hp
  have one := oneBlockEnergy_nonneg H L B a (Or.inr (Or.inr rfl)) _ pos
  rcases a with (q|b)|j
  · exact one
  · cases hs : blockSite b with
    | inl i => simp [jointSite,hs] at mid
    | inr i => simpa only [singletonRecovered,hs] using one
  · exact one

private theorem grossShape_nonneg {J : Type} [Fintype J] [DecidableEq J] (z : J → ℝ)
    (hz : ∀ a, 0 ≤ z a) (j : J → Fin 2) (k n : ℕ) : 0 ≤ selectedGrossShape z j k n := by
  classical
  have cost (b : Bool) : (0:ℚ) ≤ matchingWordCostQ b := by cases b <;> decide +kernel
  have pair : 0 ≤ matchingWordSum z j := by
    unfold matchingWordSum
    apply div_nonneg _ (by norm_num)
    exact sum_nonneg fun a _ => sum_nonneg fun b _ =>
      mul_nonneg (by exact_mod_cast cost (j a==j b)) (mul_nonneg (hz a) (hz b))
  have single : 0 ≤ Sarkozy.Allocation.firstSum z := sum_nonneg fun a _ => hz a
  unfold selectedGrossShape
  apply add_nonneg (add_nonneg (ite_nonneg pair le_rfl) (ite_nonneg (mul_nonneg (by norm_num) single) le_rfl))
  split_ifs with even
  · rcases even with rfl|rfl|rfl
    · exact_mod_cast (by decide +kernel : (0:ℚ) ≤ pureFoldCostQ 2)
    · exact_mod_cast (by decide +kernel : (0:ℚ) ≤ pureFoldCostQ 4)
    · exact_mod_cast (by decide +kernel : (0:ℚ) ≤ pureFoldCostQ 6)
  · exact le_rfl

attribute [local irreducible] physicalMeanWords

/-- The gross comparison sum on the other side also has favorable sign.
This includes the orientation-dependent matching coefficients and the full
variance reserve in the pure-fold cases. -/
theorem physicalGrossEnergy_nonneg (R : PhysicalComparisonRates hW) (left : Bool) (L : ℕ) (B : Finset ℤ) :
    0 ≤ physicalGrossEnergy U g H R left L B := by
  unfold physicalGrossEnergy
  apply sum_nonneg
  intro t ht
  have rate : 0 ≤ commonComparisonRate hW t.2.1 t.2.2 := by
    unfold commonComparisonRate
    exact mul_nonneg (rawMeanPrice_nonneg hW t.2.1)
      (grossShape_nonneg (relativeMatching hW t.2.1) (relativeMatching_nonneg hW t.2.1)
        (fun a => t.2.2 a.val) (foldMask t.2.1).card (matchingMask t.2.1).card)
  unfold physicalDiagramEnergy
  exact mul_nonneg (rate.trans (R.reserve L t ht)) (meanOrientedEnergy_nonneg U g H left L B t.2.1 t.2.2)

end Sarkozy.RecordInduction.Selected.Repair
