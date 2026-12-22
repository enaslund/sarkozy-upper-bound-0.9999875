module

public import Supplement.PhysicalSelectedJointChiBranch

/-! Both physical singleton fold restorations, using the Section 22 range
and chi-square caps for the first 26 pieces and the native laws on the rest. -/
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

private theorem contract_root {J : Type} [Fintype J] [DecidableEq J] {X : J → Type}
    [∀ j,Fintype (X j)] [∀ j,DecidableEq (X j)] (c : ReflectionCut Slot) (O : ∀ j,SlotMeasure (X j))
    (a : J) (hO : ∀ b,c.Positive (O b)) (F : (∀ j,X j) → ℝ) (u : FiniteLaw (Slot → X a))
    (hm : minusMarginal c u.weight = plusMarginal c u.weight) :
    insertionEnergy O a F (signedIntegral u.weight)  ≤  insertionEnergy O a F (c.diagonalLaw (plusMarginal c u.weight)) := by
  have hh := abs_energy_le_diagonal_marginals c O a (fun b _ => hO b) u.nonneg F
  rw [hm,Real.mul_self_sqrt (energy_diagonalLaw_nonneg c O a (fun b _ => hO b) (plusMarginal_nonneg c u.nonneg) F)] at hh
  exact (le_abs_self _).trans hh

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) {G : Refinement (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily}
  {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (I := (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily)
    (prefixOnly (I := U.toPrefix (hMR := hMR) (hFour := hFour) prices) G) d)

local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP
local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail

/-- The root mean of the physical orbit energy bounds the actual root integral;
the fold mean equals the old folded integral. -/
theorem physical_fold_orbit_means (L : ℕ) (B : Finset ℤ) (b : Blk) (i : Fin 33) (hn : MiddleNonempty (primes b)) (j : Fin 2) :
    let a : ScaleAtom L := .inl (.inr b)
    let Y := oneBlockEnergy H L B a
    let η := foldOrbitEnergy U H L B b j
    Y (oldRootMeasure i hn)  ≤  (rootHalfLaw (primes b) hn (root i) j).expect η ∧
    Y (oldFold b i hn j) = (foldHalfLaw (primes b) hn j).expect η := by
  intro a Y η
  let c := firstChamberCut (foldCutA j)
  let μ := midComponent (middleBlockFieldLaws (primes b) hn ((root i).law _ hn)) OpsVariance.rootIdx
  let ν := rootHalfLaw (primes b) hn (root i) j
  let foldLaw := foldHalfLaw (primes b) hn j
  have hr := eval_chamber_orbits c ν (rootHalf_translate _ hn _ j) Y
  have hf := eval_chamber_orbits c foldLaw (foldHalf_translate _ hn j) Y
  have hh := contract_root (X := BlockFrame.BlockLabel paperM0 blocks paperTail L) c ((productionData H).R.law paperTail L) a
    ((productionData H).law_positive (isFamilyCut_fold j) L) (blockLift paperM0 blocks paperTail L B) μ
    (physical_root_halves (primes b) hn (root i) j)
  have heq : plusMarginal c μ.weight=ν.weight := (UpperComparison.halfMarginalPlus_signedIntegral c μ.weight).symm.trans (oldRoot_half i hn j)
  rw [heq] at hh
  refine ⟨hh.trans_eq hr,?_⟩
  have hfold : oldFold b i hn j=c.diagonalLaw foldLaw.weight := (eq_diagonalLaw_of_isDiagonalAt c (isDiagonalAt_fold _ j)).trans (congrArg _ (oldFold_half i hn j))
  rw [hfold]; exact hf

noncomputable def pieceFoldChi (b : Blk) (i : Fin 33) (hn : MiddleNonempty (primes b)) (j : Fin 2) :=
  if i.val<26 then uniformPieceChi i else chiSq (rootHalfLaw (primes b) hn (root i) j).weight (foldHalfLaw (primes b) hn j).weight

/-- The proved main term in the squared orbit norm, in energy units. -/
noncomputable def foldOrbitMain (L : ℕ) (B : Finset ℤ) (b : Blk) :=
  let a : ScaleAtom L := .inl (.inr b)
  (1+scaleU blockScale M₀ Qc stageTau L)*(productionData H).Y L B*((stepR (mods L) {a} 1:ℕ):ℝ)^decay

noncomputable def restoredFoldPrice (L : ℕ) (B : Finset ℤ) (b : Blk) (i : Fin 33) (j : Fin 2) :=
  let x := max 0 (rootCarryMain U H L B b i)
  let hn := blockNonempty hW b
  max (x/pieceFoldCap b i hn j) (foldChiBranch x (foldOrbitMain U H L B b) (pieceFoldChi b i hn j))

private theorem error_max {x y m e M : ℝ} (hm : 0 ≤ m) (he : 0 ≤ e) (hM : 1 ≤ M) (hy : 0 ≤ y)
    (h : x-m*e ≤ M*y) : max 0 x/M ≤ y+(2*m+1)*e := by
  rw [div_le_iff₀ (zero_lt_one.trans_le hM)]
  have herr : m*e  ≤  ((2*m+1)*e)*M := (mul_le_mul_of_nonneg_right (by linarith) he).trans
    (le_mul_of_one_le_right (mul_nonneg (by linarith) he) hM)
  apply max_le
  · exact mul_nonneg (add_nonneg hy (mul_nonneg (by linarith) he)) (zero_le_one.trans hM)
  · nlinarith only [h,herr]

private theorem root_main_le {Y h u k : ℝ} (hY : 0 ≤ Y) (hh : 0 ≤ h) (hu : 0 ≤ u) (hk : 1 ≤ k) :
    max 0 ((1+h-(1+u)*h*k)*Y)  ≤ Y := by
  apply max_le hY
  have hg : h ≤ (1+u)*h*k := (le_mul_of_one_le_left hh (by linarith)).trans (le_mul_of_one_le_right (mul_nonneg (by linarith) hh) hk)
  exact ((mul_le_mul_of_nonneg_right (show 1+h-(1+u)*h*k ≤ 1 by linarith only [hg]) hY).trans_eq (one_mul _))

/-- The full lower F₂ branch on the actual two old-fold energies. Both
moment errors are absorbed linearly and their constant is uniform in the block. -/
theorem physical_fold_chi_restoration (ao : Target.AhlgrenOno) :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (b : Blk) (i : Fin 33), blockSite b = .inl i → ∀ j : Fin 2,
      let a : ScaleAtom L := .inl (.inr b)
      let hn := blockNonempty hW b
      restoredFoldPrice U H L B b i j  ≤  oneBlockEnergy H L B a (oldFold b i hn j) +
        (2*mass (nonrootMeasure i hn)+1)*((c*(L:ℝ)^(-(1/250:ℝ)))*density (blockScale*L) B)) := by
  obtain ⟨c₁,h₁,ht⟩ := physical_root_carries_singleton U H
  obtain ⟨c₂,h₂,hsq⟩ := physical_fold_orbit_L2 U H
  refine ⟨c₁+c₂,add_nonneg h₁ h₂,?_⟩
  filter_upwards [ht,hsq] with L hr hmoment
  intro C hC hi B hB hY b i hs j a hn
  let Y := oneBlockEnergy H L B a
  let ν := rootHalfLaw (primes b) hn (root i) j
  let μ := foldHalfLaw (primes b) hn j
  let η := foldOrbitEnergy U H L B b j
  let m := mass (nonrootMeasure i hn)
  let cx := rootCarryMain U H L B b i
  let x := max 0 cx
  let T := foldOrbitMain U H L B b
  let χ := pieceFoldChi b i hn j
  let E (c : ℝ) := c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B
  let e := E (c₁+c₂)
  have heq (c t : ℝ) (hc : c ≤ t) : E c ≤ E t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ _)
  have he : 0 ≤ e := mul_nonneg (mul_nonneg (add_nonneg h₁ h₂) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ _)
  have hη (z) : 0 ≤ η z := oneBlockEnergy_nonneg H L B a (isFamilyCut_fold j) _ (chamberOrbit_positive _ z)
  have hm : 0 ≤ m := (physical_nonroot_mass_pos i hn).le
  have hbase : 0 ≤ (productionData H).Y L B := (Param.counterexample_pos params hC hY).le
  have hu := scaleU_nonneg blockScale M₀ Qc stageTau L
  have hx : x ≤ (productionData H).Y L B := root_main_le hbase hm hu ((productionData H).one_le_selectionFactor (by norm_num [decay]) L a)
  have hstep : 1 ≤ ((stepR (mods L) {a} 1:ℕ):ℝ)^decay := Real.one_le_rpow (by exact_mod_cast (leastSquare_pos _)) (by norm_num [decay])
  have hT : x ≤ T := hx.trans ((le_mul_of_one_le_left hbase (by linarith only [hu] : 1 ≤ 1+scaleU blockScale M₀ Qc stageTau L)).trans
    (le_mul_of_one_le_right (mul_nonneg (by linarith only [hu]) hbase) hstep))
  obtain ⟨hroot,hfold⟩ := physical_fold_orbit_means U H L B b i hn j
  have hh : cx-m*E c₁  ≤  Y (oldRootMeasure i hn) := hr C hC hi B hB hY b i hs
  have hmom : √(μ.expect (fun z => η z^2))  ≤  T+e := (hmoment C hC hi B hB hY b i hs j).trans
    (add_le_add le_rfl (heq _ _ (by linarith only [h₁] : c₂ ≤ c₁+c₂)))
  have hr1 : cx-m*e ≤ Y (oldRootMeasure i hn) := (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (heq _ _ (by linarith only [h₂] : c₁ ≤ c₁+c₂)) hm) cx).trans hh
  have hr2 : x-m*e ≤ ν.expect η := by
    rw [sub_le_iff_le_add]
    exact max_le (add_nonneg (ν.expect_nonneg hη) (mul_nonneg hm he)) (sub_le_iff_le_add.mp (hr1.trans hroot))
  have hcap : rootFoldMaximum _ hn (root i) j ≤ pieceFoldCap b i hn j ∧ chiSq ν.weight μ.weight ≤ χ := by
    by_cases hi : i.val<26
    · simpa only [χ,pieceFoldChi,pieceFoldCap,hi,ite_true] using physical_uniform_piece hs hi hn hW ao j
    · simp [pieceFoldCap,χ,pieceFoldChi,hi,ν,μ]
  have hmean : 0 ≤ Y (oldFold b i hn j) := hfold ▸ μ.expect_nonneg hη
  have hpoint := error_max hm he ((one_le_rootFoldMaximum ..).trans hcap.1) hmean ((hr1.trans
    (physical_root_to_old_fold U H L B b i hn j)).trans (mul_le_mul_of_nonneg_right hcap.1 hmean))
  have hchi := chiBranch_le_fold_mean μ ν (physical_root_half_ac _ hn _ j) η hη (le_max_left 0 cx) hT
    (mul_nonneg hm he) he hcap.2 hr2 hmom
  apply max_le hpoint
  rw [hfold]
  exact hchi.trans_eq (congrArg (μ.expect η+·) (by ring))

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
