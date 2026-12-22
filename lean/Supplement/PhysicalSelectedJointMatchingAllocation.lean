module

public import Supplement.PhysicalSelectedJointFilledMatching

/-! The selected mean allocation after both orientations of the native matching
pair are transferred to old folds by the chamber polarization inequality. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.PaperFrame Sarkozy.DensityFibre
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production
  Sarkozy.FourierArithmetic Sarkozy.Structured Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.OpsVariance
  Sarkozy.Variance Sarkozy.Functional Sarkozy.DensityChain2 Sarkozy.DensityChain Sarkozy.IndexSupport
  Sarkozy.FirstStagePaper Sarkozy.MiddleRecords ChosenMiddle

namespace ChosenMiddle

noncomputable def matchingFoldWeight (w : Target.Weil) (b : Blk) (i : Fin 33) (hn : MiddleNonempty (primes b)) (j : Fin 2) :=
  foldMeanWeight b i hn (physicalFolds w b) j + filledMatchingWeight w b i hn

theorem matchingFoldWeight_nonneg (w : Target.Weil) (b : Blk) (i : Fin 33) (hn : MiddleNonempty (primes b)) (j : Fin 2) :
    0 ≤ matchingFoldWeight w b i hn j := add_nonneg (foldMeanWeight_nonneg ..) (filledMatchingWeight_nonneg ..)

noncomputable def matchingFoldError (w : Target.Weil) (b : Blk) : ℝ :=
  match blockSite b with
  | .inl i => let hn := blockNonempty w b
    (∑ j,matchingFoldWeight w b i hn j)*(2*mass (nonrootMeasure i hn)+1)+filledMatchingCharge w b i hn
  | .inr _ => 0

theorem matchingFoldError_nonneg (w : Target.Weil) (b : Blk) : 0 ≤ matchingFoldError w b := by
  cases hs : blockSite b with
  | inl i =>
    rw [matchingFoldError,hs]
    exact add_nonneg (mul_nonneg (sum_nonneg fun j _ => matchingFoldWeight_nonneg ..)
      (add_nonneg (mul_nonneg (by norm_num) (physical_nonroot_mass_pos ..).le) zero_le_one)) (filledMatchingCharge_nonneg ..)
  | inr _ => simp [matchingFoldError,hs]

private theorem pair_price {p x z : Fin 2 → ℝ} {k V T M f e : ℝ}
    (hw : ∀ j,0 ≤ z j+k) (hx : ∀ j,p j ≤ x j+f*e)
    (hm : k*(x 0+x 1)-V*T ≤ M+V*e) :
    (∑ j,(z j+k)*p j)-V*T ≤ (∑ j,z j*x j)+M+((∑ j,(z j+k))*f+V)*e := by
  have h₀ := mul_le_mul_of_nonneg_left (hx 0) (hw 0)
  have h₁ := mul_le_mul_of_nonneg_left (hx 1) (hw 1)
  simp only [Fin.sum_univ_two]
  nlinarith only [h₀,h₁,hm]

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) {G : Refinement (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily}
  {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (I := (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily)
    (prefixOnly (I := U.toPrefix (hMR := hMR) (hFour := hFour) prices) G) d)

noncomputable def matchingFoldPrice (L : ℕ) (B : Finset ℤ) (b : Blk) (i : Fin 33) :=
  let hn := blockNonempty hW b
  (∑ j, matchingFoldWeight hW b i hn j * restoredFoldPrice U H L B b i j) -
    filledMatchingCharge hW b i hn * foldOrbitMain U H L B b

/-- A scalar price on the complete restored fold and matching singleton at any
middle site. Both native matching orientations and the H filling contribute their exact weights. -/
theorem physical_matching_fold_price (ao : Target.AhlgrenOno) :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (b : Blk) (i : Fin 33),blockSite b = .inl i →
      let hn := blockNonempty hW b
      let C := physicalFolds hW b
      let Y := oneBlockEnergy H L B (.inl (.inr b))
      matchingFoldPrice U H L B b i ≤ (Y (restoredOneBlock b i hn C)+Y ((jointFrame b i hn).P⁻¹ • (jointFrame b i hn).Hdiag)) +
        matchingFoldError hW b*(c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B)) := by
  obtain ⟨c₁,h₁,ht⟩ := physical_fold_chi_restoration U H ao
  obtain ⟨c₂,h₂,hm⟩ := physical_filled_matching_energy U H
  refine ⟨c₁+c₂,add_nonneg h₁ h₂,?_⟩
  filter_upwards [ht,hm] with L hL hs
  intro K hK hi B hB hY b i hb hn C Y
  let E (v : ℝ) := v*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B
  let e := E (c₁+c₂)
  let f := 2*mass (nonrootMeasure i hn)+1
  let z := foldMeanWeight b i hn C
  let k := filledMatchingWeight hW b i hn
  let V := filledMatchingCharge hW b i hn
  let x (j : Fin 2) := Y (oldFold b i hn j)
  let D := jointFrame b i hn
  have he {v t : ℝ} (h : v ≤ t) : E v ≤ E t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ _)
  have hf : 0 ≤ f := add_nonneg (mul_nonneg (by norm_num) (physical_nonroot_mass_pos ..).le) zero_le_one
  have hfold (j : Fin 2) : restoredFoldPrice U H L B b i j ≤ x j+f*e := (hL K hK hi B hB hY b i hb j).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (he (le_add_of_nonneg_right h₂)) hf))
  have hmatch : k*(x 0+x 1)-V*foldOrbitMain U H L B b ≤ (Y (matchingMean b i hn C)+Y (D.P⁻¹ • D.Hdiag))+V*e :=
    (hs K hK hi B hB hY b i hb).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (he (le_add_of_nonneg_left h₁)) (filledMatchingCharge_nonneg ..)))
  have hr : restoredOneBlock b i hn C = (∑ j : Fin 2,z j • oldFold b i hn j)+matchingMean b i hn C := rfl
  rw [hr,map_add,map_sum,matchingFoldError,hb]
  simp only [map_smul,smul_eq_mul]
  rw [add_assoc (∑ j,z j*Y (oldFold b i hn j))]
  simp only [map_smul,smul_eq_mul] at hmatch
  exact pair_price (z:=z) (k:=k) (fun j => matchingFoldWeight_nonneg hW b i hn j) hfold hmatch

end ChosenMiddle

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A)
local notation "Native" => signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)
variable {d : LedgerInputs.Channel → ℝ} (H : ComplementBounds (prefixOnly (refinementOfMiddle
  (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
  (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

noncomputable def matchingSingleton (left : Bool) (L : ℕ) (B : Finset ℤ) : ScaleAtom L → ℝ
  | .inl (.inr b) =>
    let a : ScaleAtom L := .inl (.inr b)
    match blockSite b with
    | .inl i =>
      matchingFoldPrice U H L B b i
    | .inr _ => singletonRecovered U g H left L B a
  | .inl (.inl q) => singletonRecovered U g H left L B (.inl (.inl q))
  | .inr j => singletonRecovered U g H left L B (.inr j)

noncomputable def matchingMeanCredit (left : Bool) (L : ℕ) (B : Finset ℤ) :=
  (∑ a,matchingSingleton U g H left L B a)+retainedMultiCredit H left L B

private noncomputable def priceWithoutMatching (L : ℕ) (B : Finset ℤ) (b : Blk) (i : Fin 33) :=
  let D := jointFrame b i (blockNonempty hW b)
  let Y := oneBlockEnergy H L B (.inl (.inr b))
  (matchingFoldPrice U H L B b i - Y (D.P⁻¹ • D.Hdiag)) - Y
    (matchingMean b i (blockNonempty hW b) (physicalFolds hW b))

private theorem matchingMeanCredit_eq (left : Bool) (L : ℕ) (B : Finset ℤ) :
    matchingMeanCredit U g H left L B = foldMeanCreditWith U g H (priceWithoutMatching U g H) left L B := by
  unfold matchingMeanCredit foldMeanCreditWith
  apply congrArg (·+retainedMultiCredit H left L B)
  apply sum_congr rfl
  rintro ((q|b)|j) _
  · rfl
  · cases hs : blockSite b <;> simp [matchingSingleton,foldSingletonWith,hs,priceWithoutMatching]
  · rfl

/-- Allocation on the native signed selection with scalar prices for all four
middle singleton arms. The H diagonal has also been priced through its true matching marginals. -/
theorem recoveredSingletonBound_of_matching (ao : Target.AhlgrenOno) {h : ℝ}
    (hb : FoldAllocationBound U g H (matchingMeanCredit U g H) h) : RecoveredSingletonBound U g H h := by
  apply recoveredSingletonBound_of_meanCredit U g H hb (∑ b,matchingFoldError hW b)
    (sum_nonneg fun b _ => matchingFoldError_nonneg hW b)
  simp_rw [matchingMeanCredit_eq U g H]
  apply foldMeanCredit_le_of_site_price U g H (priceWithoutMatching U g H) (matchingFoldError hW) (matchingFoldError_nonneg hW)
  obtain ⟨c,hc,ht⟩ := physical_matching_fold_price U H ao
  refine ⟨c,hc,?_⟩
  filter_upwards [ht] with L hL
  intro K hK hi B hB hY b i hs
  dsimp only [priceWithoutMatching]
  rw [sub_add_cancel]
  apply sub_le_iff_le_add.mpr
  exact (hL K hK hi B hB hY b i hs).trans_eq (by ring)

variable (K : ComplementBounds (prefixOnly (blockRefinement (refinementOfMiddle
  (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
  (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g))))) d)

def MatchingBlockBound (h : ℝ) : Prop :=
  let P := transferSingletonBounds U g (blockRefinement_middle Native) K
  FoldAllocationBound U g P (matchingMeanCredit U g P) h

theorem recoveredBlockSingletonBound_of_matching (ao : Target.AhlgrenOno) {h : ℝ} (hb : MatchingBlockBound U g K h) :
    RecoveredBlockSingletonBound U g K h := recoveredSingletonBound_of_matching U g _ ao hb

end Sarkozy.RecordInduction.Selected.Repair
