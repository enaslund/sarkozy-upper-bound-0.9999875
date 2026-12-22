module

public import Supplement.PhysicalSelectedJointFoldOrbit
public import Supplement.PhysicalSelectedJointWeightedSingleton
public import Supplement.PhysicalSelectedJointPieceAllocation

/-! The physical L² bound for the orbit energy itself, obtained by testing
weighted single-site production with that same nonnegative orbit energy. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Filter Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.PaperFrame Sarkozy.DensityFibre
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production
  Sarkozy.FourierArithmetic Sarkozy.Structured Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.OpsVariance
  Sarkozy.Variance Sarkozy.Functional Sarkozy.DensityChain2 Sarkozy.DensityChain Sarkozy.IndexSupport
  Sarkozy.FirstStagePaper Sarkozy.MiddleRecords Sarkozy.Labellings Sarkozy.SignedComponents Sarkozy.SignedDecomp
  Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityUpgrade Sarkozy.MiddleComparison
  Sarkozy.TheoremCBlock Sarkozy.PartVRecords

section Invariance
variable {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ k,Fact (pr k).Prime] (hn : MiddleNonempty pr)

theorem foldHalf_translate (j : Fin 2) (s : PartV.BlockLabel pr) (f : ((firstChamberCut (foldCutA j)).Half → PartV.BlockLabel pr) → ℝ) :
    (foldHalfLaw pr hn j).expect (fun z => f (fun v => z v+s)) = (foldHalfLaw pr hn j).expect f := by
  let read (y : Fin 3 × Fin 2 → PartV.BlockLabel pr) := fun v : (firstChamberCut (foldCutA j)).Half => y (midEmission (Labellings.fold (foldPat j)) v.val)
  have hf := blockGraphLaw_expect_affine pr _ hn.F2 1 s (fun k => by simp) (fun z => f (read z))
  simp only [Pi.one_apply,one_mul] at hf
  simp only [foldHalfLaw,FiniteLaw.expect_map,Function.comp_def]
  exact hf

theorem rootHalf_translate (t : Root) (j : Fin 2) (s : PartV.BlockLabel pr) (f : ((firstChamberCut (foldCutA j)).Half → PartV.BlockLabel pr) → ℝ) :
    (rootHalfLaw pr hn t j).expect (fun z => f (fun v => z v+s)) = (rootHalfLaw pr hn t j).expect f := by
  let read (y : ZMod 6 × Fin 2 → PartV.BlockLabel pr) := fun v : (firstChamberCut (foldCutA j)).Half => y (midEmission id v.val)
  have hf : (t.law pr hn).expect (fun z => f (read (fun v k => (1:PartV.BlockLabel pr) k*z v k+s k))) = (t.law pr hn).expect (fun z => f (read z)) := by
    cases t with
    | uniform => exact blockGraphLaw_expect_affine pr _ hn.L2 1 s (fun k => by simp) (fun z => f (read z))
    | individual u => exact individualBlockRoot_affine pr u hn.L2 1 s (fun k => by simp) (fun z => f (read z))
    | coherent => exact coherentBlockRoot_affine pr CoherentDictionary.dictionary39 (67/40) (by norm_num : (0:ℚ)<1/100) hn.L2 1 s (fun k => by simp) (fun z => f (read z))
  simp only [Pi.one_apply,one_mul] at hf
  simp only [rootHalfLaw,FiniteLaw.expect_map,Function.comp_def]
  exact hf

end Invariance

private theorem self_test {S m A e : ℝ} (hS : 0 ≤ S) (hA : 0≤A) (he : 0≤e) (hm : m≤√S)
    (h : S ≤ √S*A + e*m) : √S ≤ A+e := by
  rcases (Real.sqrt_nonneg S).eq_or_lt with hr|hr
  · rw [←hr]; exact add_nonneg hA he
  · apply le_of_mul_le_mul_left _ hr
    rw [←sq,Real.sq_sqrt hS,mul_add]
    exact h.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left hm he).trans_eq (mul_comm ..)))

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) {G : Refinement (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily}
  {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (I := (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily)
    (prefixOnly (I := U.toPrefix (hMR := hMR) (hFour := hFour) prices) G) d)

local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP
local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail

/-- The §31 folded orbit energy at the selected factor, with every other
block at its actual reference. -/
noncomputable def foldOrbitEnergy (L : ℕ) (B : Finset ℤ) (b : Blk) (j : Fin 2)
    (z : (firstChamberCut (foldCutA j)).Half → PartV.BlockLabel (primes b)) : ℝ :=
  oneBlockEnergy H L B (.inl (.inr b)) (chamberOrbit (firstChamberCut (foldCutA j)) z)

/-- Both physical orientations on all 33 middle pieces satisfy the self-tested
second-moment estimate for the actual integer-set energy. -/
theorem physical_fold_orbit_L2 :
    ∃ c : ℝ, 0≤c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (b : Blk) (i : Fin 33), blockSite b=.inl i → ∀ j : Fin 2,
      let a : ScaleAtom L := .inl (.inr b)
      let μ := foldHalfLaw (primes b) (blockNonempty hW b) j
      let η := foldOrbitEnergy U H L B b j
      √(μ.expect (fun z => η z^2)) ≤ (1+scaleU blockScale M₀ Qc stageTau L)*(productionData H).Y L B*
        ((stepR (mods L) {a} 1:ℕ):ℝ)^decay + c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B) := by
  obtain ⟨c,hc,ht⟩ := physical_weighted_singleton H
  refine ⟨c,hc,?_⟩
  filter_upwards [ht,physicalPrefix_small U H] with L hL hsmall
  intro C hC hi B hB hY b i hs j a μ η
  let cut := firstChamberCut (foldCutA j)
  let S := μ.expect (fun z => η z^2)
  let K := weightedChamberOrbit cut μ η
  let D := (1+scaleU blockScale M₀ Qc stageTau L)*(productionData H).Y L B*((stepR (mods L) {a} 1:ℕ):ℝ)^decay
  let e := c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B
  have hη (z) : 0≤η z := oneBlockEnergy_nonneg H L B a (isFamilyCut_fold j) _ (chamberOrbit_positive cut z)
  have he : 0≤e := mul_nonneg (mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ _)
  have hD : 0≤D := mul_nonneg (mul_nonneg (by linarith [scaleU_nonneg blockScale M₀ Qc stageTau L])
    (Param.counterexample_pos params hC hY).le) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hp (k) : 2^18≤primes b k := (by decide : 2^18≤2^24).trans ((table_check i).1.trans (blockPrimes_mem_piece hs k).1)
  have hm := weightedChamberOrbit_moment cut μ η hη _ _ (StrongFold.physical_weighted_fold (primes b) (blockNonempty hW b)
    hp (fun k => (blockPrimes_mod_ge b k).1) j η)
  have hstep := hL C hC hi B hB hY a K (√S) (weightedChamberOrbit_positive cut μ hη) (Real.sqrt_nonneg _) hm
    (hsmall {a} (fun _ => by simp [a]))
  have hmass : mass K= μ.expect η := weightedChamberOrbit_mass cut μ η
  have hval : oneBlockEnergy H L B a K=S := (eval_weightedChamberOrbit cut μ η (oneBlockEnergy H L B a)).trans
    (μ.expect_congr fun z => (sq (η z)).symm)
  have hS : 0≤S := μ.expect_nonneg fun _ => sq_nonneg _
  rw [hval,abs_of_nonneg hS,hmass] at hstep
  have hm1 : μ.expect η≤√S := Real.le_sqrt_of_sq_le (μ.mean_sq_le_second_moment η)
  apply self_test hS hD he hm1
  exact hstep.trans_eq (congrArg (√S*D+·) (by dsimp only [e]; ring))

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
