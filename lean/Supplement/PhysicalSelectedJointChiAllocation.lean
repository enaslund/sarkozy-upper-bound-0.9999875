module

public import Supplement.PhysicalSelectedJointRestoredFold

/-! The joint allocation after the quadratically restored physical one-block
folds, at the existing selected block witness and with the original matching
and higher-support credits. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.PaperFrame Sarkozy.DensityFibre
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production
  Sarkozy.FourierArithmetic Sarkozy.Structured Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.OpsVariance
  Sarkozy.Variance Sarkozy.Functional Sarkozy.DensityChain2 Sarkozy.DensityChain Sarkozy.IndexSupport
  Sarkozy.FirstStagePaper Sarkozy.MiddleRecords ChosenMiddle

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A)
local notation "Native" => signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)
variable {d : LedgerInputs.Channel → ℝ} (H : ComplementBounds (prefixOnly (refinementOfMiddle
  (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
  (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

noncomputable def chiFoldError (w : Target.Weil) (b : Blk) : ℝ :=
  match blockSite b with
  | .inl i => let hn := blockNonempty w b
    (∑ j,foldMeanWeight b i hn (physicalFolds w b) j)*(2*mass (nonrootMeasure i hn)+1)
  | .inr _ => 0

theorem chiFoldError_nonneg (w : Target.Weil) (b : Blk) : 0 ≤ chiFoldError w b := by
  cases hs : blockSite b with
  | inl i =>
    rw [chiFoldError,hs]
    exact mul_nonneg (sum_nonneg fun j _ => foldMeanWeight_nonneg ..)
      (add_nonneg (mul_nonneg (by norm_num) (physical_nonroot_mass_pos ..).le) zero_le_one)
  | inr _ => simp [chiFoldError,hs]

noncomputable def chiFoldPrice (L : ℕ) (B : Finset ℤ) (b : Blk) (i : Fin 33) : ℝ :=
  ∑ j : Fin 2, foldMeanWeight b i (blockNonempty hW b) (physicalFolds hW b) j * restoredFoldPrice U H L B b i j

/-- The price at both true old-fold orientations is evaluated using the
physical L² and root-carry estimates. Remaining signed and matching terms
are exactly the original selected ones. -/
theorem recoveredSingletonBound_of_chiFold (ao : Target.AhlgrenOno) {h : ℝ}
    (hb : FoldAllocationBound U g H (foldMeanCreditWith U g H (chiFoldPrice U g H)) h) :
    RecoveredSingletonBound U g H h := by
  apply recoveredSingletonBound_of_meanCredit U g H hb (∑ b,chiFoldError hW b) (sum_nonneg fun b _ => chiFoldError_nonneg hW b)
  apply foldMeanCredit_le_of_site_price U g H (chiFoldPrice U g H) (chiFoldError hW) (chiFoldError_nonneg hW)
  obtain ⟨c,hc,ht⟩ := physical_fold_chi_restoration U H ao
  refine ⟨c,hc,?_⟩
  filter_upwards [ht] with L hL
  intro K hK hi B hB hY b i hs hn C Y
  let e := c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B
  let w := foldMeanWeight b i hn C
  let err := (2*mass (nonrootMeasure i hn)+1)*e
  have h (j : Fin 2) : w j * restoredFoldPrice U H L B b i j ≤ w j*(Y (oldFold b i hn j)+err) :=
    mul_le_mul_of_nonneg_left (hL K hK hi B hB hY b i hs j) (foldMeanWeight_nonneg ..)
  have hh := sum_le_sum (fun j (_ : j∈univ) => h j)
  simp only [mul_add,sum_add_distrib,←sum_mul] at hh
  have hr : restoredOneBlock b i hn C = (∑ j : Fin 2,w j • oldFold b i hn j)+matchingMean b i hn C := rfl
  rw [hr,map_add,map_sum,chiFoldError,hs]
  simp only [map_smul,smul_eq_mul]
  change (∑ j,w j*restoredFoldPrice U H L B b i j) + _ ≤ ((∑ j,w j*Y (oldFold b i hn j))+_) + ((∑ j,w j)*(2*mass (nonrootMeasure i hn)+1))*e
  rw [mul_assoc (∑ j,w j)]
  exact (add_le_add_left hh _).trans_eq (by ring)

variable (K : ComplementBounds (prefixOnly (blockRefinement (refinementOfMiddle
  (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
  (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g))))) d)

/-- The residual joint allocation with the physical F₂ singleton-fold lower
bound on every middle piece and the existing block selection. -/
def ChiFoldBlockBound (h : ℝ) : Prop :=
  let P := transferSingletonBounds U g (blockRefinement_middle Native) K
  FoldAllocationBound U g P (foldMeanCreditWith U g P (chiFoldPrice U g P)) h

theorem recoveredBlockSingletonBound_of_chiFold (ao : Target.AhlgrenOno) {h : ℝ} (hb : ChiFoldBlockBound U g K h) :
    RecoveredBlockSingletonBound U g K h := recoveredSingletonBound_of_chiFold U g _ ao hb

end Sarkozy.RecordInduction.Selected.Repair
