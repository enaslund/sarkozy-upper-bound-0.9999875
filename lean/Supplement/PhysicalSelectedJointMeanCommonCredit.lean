module

public import Supplement.PhysicalSelectedJointMeanRawPrices
public import Supplement.PhysicalSelectedJointFourFamilyAllocation

/-! A single table of oriented physical energies carries all four middle
mean coupons, including the marked pair and even-fold coupons on the
same quadratic fold diagram. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production Sarkozy.Structured Sarkozy.Comparison
  Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.OpsVariance Sarkozy.Variance
  Sarkozy.FirstStagePaper Sarkozy.TheoremCBlock Sarkozy.PartVRecords Sarkozy.Allocation Sarkozy.ClassData ChosenMiddle

set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192

noncomputable def paperFamilyRate {L : ℕ} (w : Target.Weil) (f : ScaleAtom L → Bool)
    (σ : ScaleAtom L → MeanSupport.Coarse) (c : MeanSupport.Family) := open Classical in
  if meanFibreAdmissible f σ c then paperMeanCoefficient w f σ c*(∏ a,meanFoldFactor w σ a) else 0

noncomputable def commonMeanRate {L : ℕ} (w : Target.Weil) (f : ScaleAtom L → Bool) (σ : ScaleAtom L → MeanSupport.Coarse) :=
  averagedPolarCoefficient w f σ+paperFamilyRate w f σ .matching+paperFamilyRate w f σ .odd+paperFamilyRate w f σ .even

def CommonMiddleMask {L : ℕ} (f : ScaleAtom L → Bool) := MiddleSupport (activeMask f) ∧ ((activeMask f).powersetCard 2).Nonempty

noncomputable def compatibleMeanChoices {L : ℕ} (f : ScaleAtom L → Bool) := open Classical in
  univ.filter (MeanSupport.Fits f)

private theorem sum_mean_family {Y : Type} [AddCommMonoid Y] (p : MeanSupport.Family → Y) :
    (∑ c,p c)=p .alpha+p .matching+p .odd+p .even+p .residual := by
  change ∑ c∈({.alpha,.matching,.odd,.even,.residual} : Finset MeanSupport.Family),p c=_
  simp [add_assoc]

private theorem interchange_average {T S : Type} [Fintype S] (P : Finset T) (w : T → S → ℝ) (z : S → ℝ) :
    (∑ σ,((∑ T∈P,w T σ)/(P.card:ℝ))*z σ)=(∑ T∈P,∑ σ,w T σ*z σ)/(P.card:ℝ) := by
  simp_rw [div_mul_eq_mul_div,sum_mul]
  rw [←sum_div,sum_comm]

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A) {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

noncomputable def commonMeanEnergy (left : Bool) (L : ℕ) (B : Finset ℤ) (σ : ScaleAtom L → MeanSupport.Coarse) := open Classical in
  ∑ j∈univ.filter (MeanOrientationFits σ),meanOrientedEnergy U g H left L B σ j

private theorem commonMeanEnergy_eq (left : Bool) (L : ℕ) (B : Finset ℤ) (σ : ScaleAtom L → MeanSupport.Coarse) :
    commonMeanEnergy U g H left L B σ=∑ j,meanOrientedEnergy U g H left L B σ j := by
  classical
  rw [commonMeanEnergy,sum_filter]
  exact sum_congr rfl fun j _ => by by_cases h : MeanOrientationFits σ j <;> simp [h,meanOrientedEnergy_off U g H left L B σ j]

private theorem polarRate_sum (left : Bool) (L : ℕ) (B : Finset ℤ) (f : ScaleAtom L → Bool) (hm : CommonMiddleMask f) :
    (∑ σ∈compatibleMeanChoices f,averagedPolarCoefficient hW f σ*commonMeanEnergy U g H left L B σ) ≤
      polarizedMeanPrice U g H left L B f := by
  classical
  let P := (activeMask f).powersetCard 2
  have hn (σ : ScaleAtom L → MeanSupport.Coarse) : 0 ≤ averagedPolarCoefficient hW f σ :=
    div_nonneg (sum_nonneg fun T _ => prod_nonneg fun a _ => polarSiteWeight_nonneg hW f T σ a) (Nat.cast_nonneg _)
  rw [polarizedMeanPrice,ite_eq_left (show MiddleSupport (activeMask f) ∧ ((activeMask f).powersetCard 2).Nonempty from hm)]
  simp_rw [commonMeanEnergy_eq]
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun σ _ _ => mul_nonneg (hn σ)
    (sum_nonneg fun j _ => meanOrientedEnergy_nonneg U g H left L B σ j))).trans
  unfold averagedPolarCoefficient
  rw [interchange_average]
  apply le_of_eq
  apply congrArg (fun x : ℝ => x/(P.card:ℝ))
  exact sum_congr rfl fun T h => (physical_polar_common_diagonals U g H left L B f hm.1 T (mem_powersetCard.mp h).1).symm

private theorem fibreRate_sum (left : Bool) (L : ℕ) (B : Finset ℤ) (f : ScaleAtom L → Bool) (hm : CommonMiddleMask f)
    (c : MeanSupport.Family) :
    (∑ σ∈compatibleMeanChoices f,paperFamilyRate hW f σ c*commonMeanEnergy U g H left L B σ) ≤
      ∑ σ,bookedMeanFibre U g H left L B f σ c := by
  classical
  rw [compatibleMeanChoices,sum_filter]
  apply sum_le_sum
  intro σ _
  by_cases fit : MeanSupport.Fits f σ
  · rw [ite_eq_left fit]
    apply le_trans _ (paperMeanFibre_le U g H left L B f σ c)
    by_cases hc : meanFibreAdmissible f σ c
    · rw [paperFamilyRate,ite_eq_left hc,commonMeanEnergy_eq,mul_sum,paperMeanFibre_oriented U g H left L B f hm.1 σ fit c hc]
    · rw [paperFamilyRate,ite_eq_right hc,zero_mul,paperMeanFibre,ite_eq_right (fun h => hc h.2.2)]
  · rw [ite_eq_right fit,bookedMeanFibre,ite_eq_right (fun e => fit e.2)]

noncomputable def commonMeanCarry (left : Bool) (L : ℕ) (B : Finset ℤ) (f : ScaleAtom L → Bool) := open Classical in
  if CommonMiddleMask f then allocatedMeanFamily U g H left L B f .residual else ∑ c,bookedMeanFamily U g H left L B f c

noncomputable def commonMeanPayment (left : Bool) (L : ℕ) (B : Finset ℤ) (f : ScaleAtom L → Bool) := open Classical in
  if CommonMiddleMask f then ∑ σ∈compatibleMeanChoices f,commonMeanRate hW f σ*commonMeanEnergy U g H left L B σ else 0

/-- The full physical common-diagonal allocation retains the remaining
positive words and every nonmiddle support at its original price. -/
theorem actual_common_mean_payment (left : Bool) (L : ℕ) (B : Finset ℤ) (f : ScaleAtom L → Bool) :
    commonMeanCarry U g H left L B f+commonMeanPayment U g H left L B f ≤ ∑ c,bookedMeanFamily U g H left L B f c := by
  classical
  by_cases hm : CommonMiddleMask f
  · simp only [commonMeanCarry,commonMeanPayment,ite_eq_left hm,commonMeanRate,add_mul,sum_add_distrib]
    rw [sum_mean_family]
    have h := add_le_add (add_le_add (add_le_add (polarRate_sum U g H left L B f hm)
      (fibreRate_sum U g H left L B f hm .matching)) (fibreRate_sum U g H left L B f hm .odd))
      (fibreRate_sum U g H left L B f hm .even)
    simp only [bookedMeanFamily]
    linarith only [h]
  · rw [commonMeanCarry,commonMeanPayment,ite_eq_right hm,ite_eq_right hm,add_zero]

end Sarkozy.RecordInduction.Selected.Repair
