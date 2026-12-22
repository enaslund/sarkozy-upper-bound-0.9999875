module

public import Supplement.PhysicalSelectedJointFoldMean
public import Supplement.PhysicalSelectedJointFoldRestoration

/-! The selected joint endpoint after evaluating both old-fold singleton
means by their actual root/half-law density factors. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.PaperFrame Sarkozy.DensityFibre
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production
  Sarkozy.FourierArithmetic Sarkozy.Structured Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.OpsVariance
  Sarkozy.Variance Sarkozy.Functional Sarkozy.DensityChain2 Sarkozy.DensityChain Sarkozy.IndexSupport
  Sarkozy.FirstStagePaper Sarkozy.MiddleRecords ChosenMiddle
open scoped Topology

local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP

noncomputable def foldMeanError (w : Target.Weil) (b : Blk) : ℝ :=
  match blockSite b with
  | .inl i => let hn := blockNonempty w b
    foldMeanRatio b i hn (physicalFolds w b)*mass (nonrootMeasure i hn)
  | .inr _ => 0

private theorem foldMeanError_nonneg (w : Target.Weil) (b : Blk) : 0 ≤ foldMeanError w b := by
  cases hs : blockSite b with
  | inl i =>
    rw [foldMeanError,hs]
    exact mul_nonneg (foldMeanRatio_nonneg ..) (physical_nonroot_mass_pos ..).le
  | inr _ => simp [foldMeanError,hs]

private noncomputable def siteError (cost : Blk → ℝ) (L : ℕ) : ScaleAtom L → ℝ
  | .inl (.inr b) => cost b
  | _ => 0

private theorem sum_siteError (cost : Blk → ℝ) (L : ℕ) : (∑ a,siteError cost L a) = ∑ b,cost b := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [siteError]

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A)
local notation "I₀" => U.toPrefix (hMR := hMR) (hFour := hFour) prices
local notation "Native" => signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)
variable {d : LedgerInputs.Channel → ℝ} (H : ComplementBounds (prefixOnly (refinementOfMiddle
  (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
  (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

noncomputable def foldSingletonWith (price : Blk → Fin 33 → ℝ) (left : Bool) (L : ℕ) (B : Finset ℤ) : ScaleAtom L → ℝ
  | .inl (.inr b) =>
    let a : ScaleAtom L := .inl (.inr b)
    match blockSite b with
    | .inl i =>
      let hn := blockNonempty hW b
      let D := jointFrame b i hn
      let C := physicalFolds hW b
      let Y := oneBlockEnergy H L B a
      price b i + Y (matchingMean b i hn C) + Y (D.P⁻¹ • D.Hdiag)
    | .inr _ => singletonRecovered U g H left L B a
  | .inl (.inl q) => singletonRecovered U g H left L B (.inl (.inl q))
  | .inr j => singletonRecovered U g H left L B (.inr j)

noncomputable def pointwiseSingleton (left : Bool) (L : ℕ) (B : Finset ℤ) : ScaleAtom L → ℝ :=
  foldSingletonWith U g H (fun b i => rootCarryMain U H L B b i *
    foldMeanRatio b i (blockNonempty hW b) (physicalFolds hW b)) left L B

noncomputable def pointwiseMeanCredit (left : Bool) (L : ℕ) (B : Finset ℤ) : ℝ :=
  (∑ a,pointwiseSingleton U g H left L B a)+retainedMultiCredit H left L B

noncomputable def foldMeanCreditWith (price : ℕ → Finset ℤ → Blk → Fin 33 → ℝ)
    (left : Bool) (L : ℕ) (B : Finset ℤ) : ℝ :=
  (∑ a,foldSingletonWith U g H (price L B) left L B a)+retainedMultiCredit H left L B

private theorem pay_fill {v w p e : ℝ} (h : v ≤ w+e) : v+p ≤ (w+p)+e := by linarith

/-- Aggregate native singleton lower bounds with a specified error coefficient for each block. -/
theorem foldMeanCredit_le_of_site_price (price : ℕ → Finset ℤ → Blk → Fin 33 → ℝ)
    (cost : Blk → ℝ) (hcost : ∀ b,0 ≤ cost b)
    (hprice : ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (b : Blk) (i : Fin 33),blockSite b = .inl i →
      let hn := blockNonempty hW b
      let C := physicalFolds hW b
      let Y := oneBlockEnergy H L B (.inl (.inr b))
      price L B b i + Y (matchingMean b i hn C) ≤ Y (restoredOneBlock b i hn C) +
        cost b*(c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B))) :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ left,foldMeanCreditWith U g H price left L B ≤ recoveredMeanCredit U g H left L B +
        (∑ b,cost b)*(c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B)) := by
  obtain ⟨c,hc,ht⟩ := hprice
  refine ⟨c,hc,?_⟩
  filter_upwards [ht] with L hL
  intro C hC hi B hB hY left
  let e := c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B
  have hsite (a) : foldSingletonWith U g H (price L B) left L B a ≤ singletonRecovered U g H left L B a + siteError cost L a*e := by
    rcases a with (q | b) | j
    · simp only [foldSingletonWith,siteError,zero_mul,add_zero,le_refl]
    · cases hs : blockSite b with
      | inl i =>
        simp only [foldSingletonWith,singletonRecovered,siteError,hs]
        exact pay_fill (hL C hC hi B hB hY b i hs)
      | inr _ =>
        simp only [foldSingletonWith,siteError,hs]
        exact le_add_of_nonneg_right (mul_nonneg (hcost b)
          (mul_nonneg (mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ _)))
    · simp only [foldSingletonWith,siteError,zero_mul,add_zero,le_refl]
  have hsum := sum_le_sum fun a (_ : a∈univ) => hsite a
  rw [sum_add_distrib,←sum_mul,sum_siteError] at hsum
  exact pay_fill hsum

theorem foldMeanCredit_le_of_price (price : ℕ → Finset ℤ → Blk → Fin 33 → ℝ)
    (hprice : ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (b : Blk) (i : Fin 33),blockSite b = .inl i →
      let hn := blockNonempty hW b
      let C := physicalFolds hW b
      let Y := oneBlockEnergy H L B (.inl (.inr b))
      price L B b i + Y (matchingMean b i hn C) ≤ Y (restoredOneBlock b i hn C) +
        (foldMeanRatio b i hn C*mass (nonrootMeasure i hn))*(c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B))) :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ left,foldMeanCreditWith U g H price left L B ≤ recoveredMeanCredit U g H left L B +
        (∑ b,foldMeanError hW b)*(c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B)) := by
  apply foldMeanCredit_le_of_site_price U g H price (foldMeanError hW) (foldMeanError_nonneg hW)
  obtain ⟨c,hc,ht⟩ := hprice
  refine ⟨c,hc,?_⟩
  filter_upwards [ht] with L hL
  intro K hK hi B hB hY b i hs
  rw [foldMeanError,hs]
  exact hL K hK hi B hB hY b i hs

theorem pointwiseMeanCredit_le :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ left,pointwiseMeanCredit U g H left L B ≤ recoveredMeanCredit U g H left L B +
        (∑ b,foldMeanError hW b)*(c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B)) :=
  foldMeanCredit_le_of_price U g H _ (physical_fold_mean_singleton U H)

/-- Remaining joint estimate with explicit finite fold-density maxima in the
singleton means. Both matching integrals and every higher support are retained. -/
def FoldAllocationBound (credit : Bool → ℕ → Finset ℤ → ℝ) (h : ℝ) : Prop :=
  ∃ e : ℕ → ℝ,Tendsto e atTop (𝓝 0) ∧ ∃ c : ℝ,0 ≤ c ∧
    Param.AtCounterexamples params (productionData H).Y fun L B =>
      63*varianceWordLoss U H L B (oneBlockVarianceWords U H L) -
        (credit true L B+credit false L B)/2 +
        (1+scaleU blockScale M₀ Qc stageTau L)*retainedBackgroundPrice H L*(productionData H).Y L B ≤
      (64*h+e L)*(productionData H).Y L B + remainder c L B

def PointwiseSingletonBound (h : ℝ) : Prop := FoldAllocationBound U g H (pointwiseMeanCredit U g H) h

private theorem pay_mean {a x y p q t z r s : ℝ} (hx : x ≤ p+t) (hy : y ≤ q+t)
    (h : a-(x+y)/2+z ≤ r+s) : a-(p+q)/2+z ≤ r+(s+t) := by linarith

/-- Apply a simultaneous lower bound on both singleton mean credits, paying
the common production error once in the resulting allocation. -/
theorem recoveredSingletonBound_of_meanCredit {h : ℝ} {credit : Bool → ℕ → Finset ℤ → ℝ}
    (hb : FoldAllocationBound U g H credit h) (K : ℝ) (hK : 0 ≤ K)
    (hcredit : ∃ v : ℝ,0 ≤ v ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ left,credit left L B ≤ recoveredMeanCredit U g H left L B +
        K*(v*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B))) :
    RecoveredSingletonBound U g H h := by
  obtain ⟨e,he,c,hc,ht⟩ := hb
  obtain ⟨v,hv,hs⟩ := hcredit
  refine ⟨e,he,c+K*v,add_nonneg hc (mul_nonneg hK hv),?_⟩
  filter_upwards [ht,hs,eventually_ge_atTop (1:ℕ)] with L hL hS h1
  intro C hC hi B hB hY
  have hadj := pay_mean (hS C hC hi B hB hY true) (hS C hC hi B hB hY false) (hL C hC hi B hB hY)
  have hp : (L:ℝ)^(-(1/250:ℝ)) ≤ (L:ℝ)^(-cancellationDecay) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1) (by norm_num [cancellationDecay])
  have herr : K*(v*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B) ≤ remainder (K*v) L B := by
    calc _ = (K*v)*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (mul_nonneg hK hv)) (density_nonneg _ _)
  rw [show remainder (c+K*v) L B = remainder c L B+remainder (K*v) L B by unfold remainder; ring]
  exact hadj.trans (add_le_add le_rfl (add_le_add le_rfl herr))

theorem recoveredSingletonBound_of_pointwise {h : ℝ} (hb : PointwiseSingletonBound U g H h) :
    RecoveredSingletonBound U g H h :=
  recoveredSingletonBound_of_meanCredit U g H hb (∑ b,foldMeanError hW b)
    (sum_nonneg fun b _ => foldMeanError_nonneg hW b) (pointwiseMeanCredit_le U g H)

variable (K : ComplementBounds (prefixOnly (blockRefinement (refinementOfMiddle
  (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
  (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g))))) d)

def PointwiseBlockSingletonBound (h : ℝ) : Prop :=
  PointwiseSingletonBound U g (transferSingletonBounds U g (blockRefinement_middle Native) K) h

theorem recoveredBlockSingletonBound_of_pointwise {h : ℝ} (hb : PointwiseBlockSingletonBound U g K h) :
    RecoveredBlockSingletonBound U g K h :=
  recoveredSingletonBound_of_pointwise U g _ hb

end Sarkozy.RecordInduction.Selected.Repair
