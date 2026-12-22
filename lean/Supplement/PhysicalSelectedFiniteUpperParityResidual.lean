module

public import Supplement.PhysicalSelectedFiniteUpperParityCredit
public import Supplement.PhysicalSelectedJointMeanPhysicalResidual

/-! The coefficient gates in the proof of the finite-upper mean proposition
in §24a. Each upper word keeps its own diagonal while the middle fold and
matching records are expanded in their physical orientations. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Finset Sarkozy.Allocation Sarkozy.ClassData Sarkozy.TheoremC Sarkozy.BlockFrame
  Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor Sarkozy.MainTarget
  Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.TheoremCBlock Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.Production Sarkozy.RecordInduction.BlockClosing
  Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.FirstStagePaper
  Sarkozy.SignedComponents Sarkozy.Variance Sarkozy.Functional Sarkozy.OpsVariance ChosenMiddle

set_option maxRecDepth 8192
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
local notation "Fₗ" => blockLift paperM0 (paperAtomMap blockMap) paperTail

private theorem finite_gates : (∀ n : Fin 11, (0:ℝ) ≤ (rhoQ:ℝ)^n.val ∧ (rhoQ:ℝ)^n.val < 63) ∧
    (∀ n : Fin 10, 1 ≤ n.val → (0:ℝ) ≤ (zetaQ n:ℝ) ∧ (zetaQ n:ℝ) < 63) := by
  have h : (∀ n : Fin 11, 0 ≤ rhoQ^n.val ∧ rhoQ^n.val < 63) ∧
      (∀ n : Fin 10, 1 ≤ n.val → 0 ≤ zetaQ n ∧ zetaQ n < 63) := by decide +kernel
  exact ⟨fun n => by exact_mod_cast h.1 n,fun n hn => by exact_mod_cast h.2 n hn⟩

/-- The strict gates hold at every fold degree, also when a matching
orientation is marked outside the finite range of enhanced coefficients. -/
theorem parity_gates (k n : ℕ) (pure : Prop) [Decidable pure] :
    ((sigmaQ:ℝ)^k*(if pure ∧ n≤10 then (rhoQ:ℝ)^n else 1) < 63) ∧
    ((sigmaQ:ℝ)^k*(if pure ∧ 1≤n ∧ n≤9 then (zetaQ n:ℝ) else (zeta0:ℝ)) < 63) := by
  have hσ : (sigmaQ:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num [sigmaQ]) (by norm_num [sigmaQ])
  have cap (c : ℝ) (h0 : 0≤c) (h : c<63) : (sigmaQ:ℝ)^k*c<63 :=
    (mul_le_of_le_one_left h0 hσ).trans_lt h
  constructor
  · split_ifs with h
    · exact cap _ (finite_gates.1 ⟨n,by omega⟩).1 (finite_gates.1 ⟨n,by omega⟩).2
    · exact cap _ zero_le_one (by norm_num)
  · split_ifs with h
    · have t := finite_gates.2 ⟨n,by omega⟩ h.2.1
      exact cap _ t.1 t.2
    · exact cap _ (by norm_num [zeta0]) (by norm_num [zeta0])

/-- The unit comparison coefficient is used on matching parities. On
opposite parities the sum marks one available middle matching position. -/
noncomputable def unframedRate (w : Target.Weil) {L : ℕ} (skews : ℕ)
    (f : ScaleAtom L → Bool) (σ : ScaleAtom L → MeanSupport.Coarse) :=
  rawMeanPrice w σ * (if Even (skews + MeanSupport.coarseCount f σ .fold)
    then 1 else firstSum (relativeMatching w σ))

/-- After pulling out the actual fold factors, the comparison has enough
coefficient for the parity-matched mean on this same middle pattern. -/
theorem parity_rate_le (w : Target.Weil) {L : ℕ} (skews : ℕ) (f : ScaleAtom L → Bool)
    (σ : ScaleAtom L → MeanSupport.Coarse) :
    parityCoefficient w skews f σ*(∏ a,meanFoldFactor w σ a) ≤ 63*unframedRate w skews f σ := by
  classical
  let n := (matchingMask σ).card
  let k := (foldMask σ).card
  let P := MeanSupport.coarseCount f σ .generic = 0
  have gates := parity_gates k n P
  have nonneg := rawMeanPrice_nonneg w σ
  have mark : 0 ≤ firstSum (relativeMatching w σ) :=
    sum_nonneg fun a _ => relativeMatching_nonneg w σ a
  rw [foldFactor_product,parityCoefficient,unframedRate]
  by_cases even : Even (skews + MeanSupport.coarseCount f σ .fold)
  · simp only [ite_eq_left even,mul_one]
    have bound := mul_le_mul_of_nonneg_right gates.1.le nonneg
    dsimp only [rawMeanPrice,k,n,P] at bound ⊢
    convert bound using 1
    all_goals ring
  · simp only [ite_eq_right even]
    have bound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right gates.2.le nonneg) mark
    dsimp only [rawMeanPrice,k,n,P] at bound ⊢
    convert bound using 1
    all_goals ring

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A) {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

noncomputable def mixedOrientedRecord (left : Bool) (L : ℕ) (ω : Choice ((productionData H).CL.T L))
    (a : ScaleAtom L) (c : MeanSupport.Coarse) (j : Fin 2) : AtomMeasure paperM0 (paperAtomMap blockMap) paperTail L a :=
  if c=.inactive then (if j=0 then outside H L ω a else 0) else meanOrientedRecord U g H left L a c j

noncomputable def mixedOrientedEnergy (left : Bool) (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L))
    (σ : ScaleAtom L → MeanSupport.Coarse) (j : ScaleAtom L → Fin 2) :=
  diagonalIntegral (tensorLaw fun a => mixedOrientedRecord U g H left L ω a (σ a) (j a)) (Fₗ L B)

theorem mixed_oriented_nonneg (left : Bool) (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L))
    (σ : ScaleAtom L → MeanSupport.Coarse) (j : ScaleAtom L → Fin 2) :
    0 ≤ mixedOrientedEnergy U g H left L B ω σ j := by
  apply energy_nonneg_of_positive reservedCut
  intro a
  cases he : σ a with
  | inactive =>
    simp only [mixedOrientedRecord,ite_true]
    split_ifs <;> first | exact outside_positive H L ω a | exact Variance.positive_zero _
  | generic =>
    simp only [mixedOrientedRecord,meanOrientedRecord,reduceCtorEq,ite_false]
    split_ifs <;> first | exact selectedMeanLetter_pos U g H true left L a .gpol | exact Variance.positive_zero _
  | matching => exact meanNativeDiagonal_positive hW L false (j a) a
  | fold => exact meanNativeDiagonal_positive hW L true (j a) a

theorem mixed_oriented_sum (left : Bool) (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L))
    (f : ScaleAtom L → Bool) (hm : MiddleSupport (activeMask f)) (σ : ScaleAtom L → MeanSupport.Coarse)
    (fit : MeanSupport.Fits f σ) :
    mixedEnergy U g H left L B ω σ = (∏ a,meanFoldFactor hW σ a)*
      ∑ j : ScaleAtom L → Fin 2,mixedOrientedEnergy U g H left L B ω σ j := by
  apply oriented_energy_sum_factors
  intro a
  by_cases hi : σ a=.inactive
  · simp [mixedCoarse,mixedOrientedRecord,hi,meanFoldFactor]
  · simpa only [mixedCoarse,mixedOrientedRecord,ite_eq_right hi] using
      mean_coarse_site U g H left L f hm σ fit a

/-- Nonnegative residual for the actual parity credit of an upper word at
each matched middle fibre, with all unchanged upper diagonals preserved. -/
theorem parity_fibre_residual (left : Bool) (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L))
    (f : ScaleAtom L → Bool) (hm : MiddleSupport (activeMask f)) (σ : ScaleAtom L → MeanSupport.Coarse)
    (fit : MeanSupport.Fits f σ) :
    parityFibre U g H left L B ω f σ ≤ 63*unframedRate hW ω.skewCount f σ*
      (∑ j : ScaleAtom L → Fin 2,mixedOrientedEnergy U g H left L B ω σ j) := by
  rw [parityFibre,ite_eq_left fit,mixed_oriented_sum U g H left L B ω f hm σ fit,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (parity_rate_le hW ω.skewCount f σ)
    (sum_nonneg fun j _ => mixed_oriented_nonneg U g H left L B ω σ j)

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
