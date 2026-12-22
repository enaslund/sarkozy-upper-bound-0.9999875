module

public import Supplement.PhysicalSelectedJointRootDensity
public import Supplement.PhysicalSelectedJointSingletonResidual

/-! Evaluate the two old-fold means by the root-carrying and half-density
bounds, retaining both matching orientations and the exact error coefficient. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Filter Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.PaperFrame Sarkozy.DensityFibre
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production
  Sarkozy.FourierArithmetic Sarkozy.Structured Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.OpsVariance
  Sarkozy.Variance Sarkozy.TheoremCBlock Sarkozy.DensityUpgrade Sarkozy.FirstStagePaper Sarkozy.MiddleRecords
  Sarkozy.PartVRecords Sarkozy.FiveType Sarkozy.Labellings Sarkozy.MiddleComparison Sarkozy.SignedComponents
  Sarkozy.MiddleRefinement Sarkozy.ClassData Sarkozy.Functional Sarkozy.DensityChain2 Sarkozy.DensityChain Sarkozy.IndexSupport
  Sarkozy.SignedDecomp
open scoped Topology

local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP

noncomputable def foldMeanWeight (b : Blk) (i : Fin 33) (hn : MiddleNonempty (primes b))
    (C : FoldComponents (primes b) hn) (j : Fin 2) : ℝ :=
  let D := jointFrame b i hn
  let k := sideCoefL D (jointReplacements b i hn C) (side i) (side i)
  (D.P⁻¹*(D.W.v .D*D.r^2)+k (.inl j))/(hX i:ℝ)

noncomputable def matchingMean (b : Blk) (i : Fin 33) (hn : MiddleNonempty (primes b))
    (C : FoldComponents (primes b) hn) : SlotMeasure (PartV.BlockLabel (primes b)) :=
  let D := jointFrame b i hn
  let k := sideCoefL D (jointReplacements b i hn C) (side i) (side i)
  ∑ j : Fin 2,k (.inr j) • oldMatching b i hn j

private theorem hX_pos : ∀ i : Fin 33,0 < hX i := by decide +kernel

theorem foldMeanWeight_nonneg (b : Blk) (i : Fin 33) (hn : MiddleNonempty (primes b))
    (C : FoldComponents (primes b) hn) (j : Fin 2) : 0 ≤ foldMeanWeight b i hn C j := by
  let D := jointFrame b i hn
  apply div_nonneg
  · exact add_nonneg (mul_nonneg (inv_nonneg.mpr D.P_pos.le) (mul_nonneg (D.W.v_nonneg _) (sq_nonneg _)))
      (sideCoefL_nonneg D _ (side_nonneg i) (side_nonneg i) _)
  · exact_mod_cast (hX_pos i).le

/-- The exact sum of the two available native fold coefficients divided by
their respective root-to-fold density maxima. -/
noncomputable def foldMeanRatio (b : Blk) (i : Fin 33) (hn : MiddleNonempty (primes b))
    (C : FoldComponents (primes b) hn) : ℝ := ∑ j : Fin 2,
  foldMeanWeight b i hn C j/rootFoldMaximum (primes b) hn (root i) j

theorem foldMeanRatio_nonneg (b : Blk) (i : Fin 33) (hn : MiddleNonempty (primes b))
    (C : FoldComponents (primes b) hn) : 0 ≤ foldMeanRatio b i hn C :=
  sum_nonneg fun j _ => div_nonneg (foldMeanWeight_nonneg b i hn C j) (zero_le_one.trans (one_le_rootFoldMaximum _ _ _ _))

private theorem fold_sum {J : Type} [Fintype J] (A M F : J → ℝ) (hA : ∀ j,0 ≤ A j) (hM : ∀ j,0 < M j)
    {v t : ℝ} (hF : ∀ j,v-t ≤ M j*F j) :
    v*(∑ j,A j/M j) ≤ (∑ j,A j*F j)+(∑ j,A j/M j)*t := by
  have h (j) : v*(A j/M j) ≤ A j*F j+(A j/M j)*t := by
    have ht : v ≤ M j*F j+t := by linarith only [hF j]
    calc _ ≤ (M j*F j+t)*(A j/M j) := mul_le_mul_of_nonneg_right ht (div_nonneg (hA j) (hM j).le)
         _ = _ := by field_simp [(hM j).ne']
  simpa only [mul_sum,sum_add_distrib,←sum_mul] using (sum_le_sum fun j (_ : j∈univ) => h j)

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) {G : Refinement (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily}
  {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (I := (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily)
    (prefixOnly (I := U.toPrefix (hMR := hMR) (hFour := hFour) prices) G) d)

noncomputable def rootCarryMain (L : ℕ) (B : Finset ℤ) (b : Blk) (i : Fin 33) : ℝ :=
  let a : ScaleAtom L := .inl (.inr b)
  let h := mass (nonrootMeasure i (blockNonempty hW b))
  (1+h-(1+scaleU blockScale M₀ Qc stageTau L)*h*selectionFactor decay paperTail (productionData H).S.selPre L a)*
    (productionData H).Y L B

/-- The two physical fold integrals have been estimated simultaneously. The
remaining one-block integral is the matching mean with both native coefficients. -/
theorem physical_fold_mean_singleton :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (b : Blk) (i : Fin 33),blockSite b = .inl i →
      let hn := blockNonempty hW b
      let a : ScaleAtom L := .inl (.inr b)
      let C := physicalFolds hW b
      let Y := oneBlockEnergy H L B a
      let t := foldMeanRatio b i hn C
      rootCarryMain U H L B b i*t + Y (matchingMean b i hn C) ≤
        Y (restoredOneBlock b i hn C) + (t*mass (nonrootMeasure i hn))*(c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B)) := by
  obtain ⟨c,hc,ht⟩ := physical_root_carries_singleton U H
  refine ⟨c,hc,?_⟩
  filter_upwards [ht] with L hL
  intro C₀ hC hi B hB hY b i hs hn a C Y t
  let m := mass (nonrootMeasure i hn)
  let e := c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B
  have hroot : rootCarryMain U H L B b i - m*e ≤ Y (oldRootMeasure i hn) := hL C₀ hC hi B hB hY b i hs
  have h := fold_sum (foldMeanWeight b i hn C) (rootFoldMaximum (primes b) hn (root i))
    (fun j => Y (oldFold b i hn j)) (foldMeanWeight_nonneg b i hn C)
    (fun j => zero_lt_one.trans_le (one_le_rootFoldMaximum _ _ _ j))
    (fun j => hroot.trans (physical_root_to_old_fold U H L B b i hn j))
  have hr : restoredOneBlock b i hn C = (∑ j : Fin 2,foldMeanWeight b i hn C j • oldFold b i hn j) + matchingMean b i hn C := rfl
  rw [hr,map_add,map_sum]
  simp only [map_smul,smul_eq_mul]
  change rootCarryMain U H L B b i*t ≤ (∑ j : Fin 2,foldMeanWeight b i hn C j*Y (oldFold b i hn j))+t*(m*e) at h
  change _ ≤ _+(t*m)*e
  linarith only [h,mul_assoc t m e]

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
