module

public import Supplement.PhysicalSelectedJointExteriorMatchingRecords

/-! At a fixed selection and a fixed set of exterior matching diagonals,
interpolate only the selected records. The squared-step cost on their union
and the paired matching lower bound give a numerical price for the exterior term. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Filter Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.PaperFrame Sarkozy.DensityFibre
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.FourierArithmetic Sarkozy.Structured
  Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.OpsVariance Sarkozy.Variance
  Sarkozy.Functional Sarkozy.DensityChain2 Sarkozy.DensityChain Sarkozy.IndexSupport Sarkozy.FirstStagePaper
  Sarkozy.MiddleRecords Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityUpgrade
  Sarkozy.TheoremCBlock Sarkozy.PartVRecords Sarkozy.EnvelopeSteps Sarkozy.ClassInputsPaper

set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false

local notation "blocks" => paperAtomMap blockMap
local notation "Fₗ" => blockLift paperM0 blocks paperTail
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP

noncomputable def matchingSupportCap (L : ℕ) (X : Finset (ScaleAtom L)) :=
  open Classical in if h : X.Nonempty then max 0 (X.sup' h (matchingSiteCap L)) else 0

theorem matchingSupportCap_bounds {L : ℕ} {X : Finset (ScaleAtom L)} (hn : X.Nonempty) (hX : MiddleSupport X) :
    0 ≤ matchingSupportCap L X ∧ matchingSupportCap L X ≤ 1/2000 ∧ ∀ a∈X,matchingSiteCap L a ≤ matchingSupportCap L X := by
  classical
  rw [matchingSupportCap,dite_eq_left hn]
  refine ⟨le_max_left ..,max_le (by norm_num) (sup'_le _ _ ?_),fun a ha => (le_sup' _ ha).trans (le_max_right ..)⟩
  intro a ha
  obtain ⟨b,_,rfl,_⟩ := hX a ha
  have hb : (6003:ℝ) ≤ blockLeast b := by exact_mod_cast (show 6003 ≤ 2^24 by decide).trans (two_pow_24_le_blockLeast b)
  exact (div_le_iff₀ (by linarith only [hb] : 0 < (blockLeast b:ℝ)-3)).mpr (by linarith only [hb])

theorem middleSupport_union {L : ℕ} {X Z : Finset (ScaleAtom L)} (hX : MiddleSupport X) (hZ : MiddleSupport Z) :
    MiddleSupport (X∪Z) := fun a ha => (mem_union.mp ha).elim (hX a) (hZ a)

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) {G : Refinement (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily}
  {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (I := (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily)
    (prefixOnly (I := U.toPrefix (hMR := hMR) (hFour := hFour) prices) G) d)

/-- Independent matching halves on X and a matching diagonal of the same
orientation on Z outside X. -/
noncomputable def exteriorMatchingEnergy (L : ℕ) (B : Finset ℤ) (X Z : Finset (ScaleAtom L)) (j : Fin 2) :=
  let m := exteriorHalf hW L j
  diagonalIntegral (tensorLaw (diagFamZ reservedCut ((productionData H).R.law paperTail L) X Z ∅ m m)) (Fₗ L B)

noncomputable def matchingFullDiagonal (L : ℕ) (X : Finset (ScaleAtom L)) (j : Fin 2) :=
  onBlocks X (fun a => reservedCut.diagonalLaw (exteriorHalf hW L j a)) ((productionData H).R.law paperTail L)

/-- Every exterior product has nonnegative reserved-cut energy. -/
theorem exteriorMatchingEnergy_nonneg (L : ℕ) (B : Finset ℤ) (X Z : Finset (ScaleAtom L))
    (hX : MiddleSupport X) (hZ : MiddleSupport Z) (j : Fin 2) : 0 ≤ exteriorMatchingEnergy U H L B X Z j := by
  classical
  apply energy_nonneg_of_positive reservedCut
  intro a
  simp only [diagFamZ,notMem_empty,ite_false]
  by_cases hx : a∈X
  · rw [ite_eq_left hx]
    exact positive_indepLaw _ (plusMarginal_nonneg _ (exteriorMatching_inputs hW L hX hx j).1)
  · rw [ite_eq_right hx]
    by_cases hz : a∈Z
    · rw [ite_eq_left hz]
      exact reservedCut.diagonalLaw_positive (plusMarginal_nonneg _ (exteriorMatching_inputs hW L hZ hz j).1)
    · rw [ite_eq_right hz]
      exact (productionData H).law_positive reservedCut_isFamilyCut L a

/-- The physical interpolation at a selected set in an arbitrary fixed
matching background. The cap is the maximum on the selected sites alone. -/
theorem physical_matching_exterior_interpolation (L : ℕ) (B : Finset ℤ) (X Z : Finset (ScaleAtom L))
    (hn : X.Nonempty) (hX : MiddleSupport X) (hZ : MiddleSupport Z) (j : Fin 2) :
    let k := matchingSupportCap L X
    alignedMatchingEnergy U H L B (X∪Z) j ≤ (1-k)*exteriorMatchingEnergy U H L B X Z j+
      k*diagonalIntegral (tensorLaw (matchingFullDiagonal U H L (X∪Z) j)) (Fₗ L B) := by
  classical
  let O := (productionData H).R.law paperTail L
  let w := exteriorMatchingWeight hW L j
  let m := exteriorHalf hW L j
  let κ := matchingSiteCap L
  have kX (a) (ha : a∈X) := exteriorMatching_inputs hW L hX ha j
  have kZ (a) (ha : a∈Z) := exteriorMatching_inputs hW L hZ ha j
  have h := energy_le_product_interpolation_blocks reservedCut O X Z
    (fun a _ _ => (productionData H).law_positive reservedCut_isFamilyCut L a) (Fₗ L B) w m
    (fun a ha => (kX a ha).1) (fun _ _ => rfl) (fun a ha => (kX a ha).2.1)
    (fun a ha => (kX a ha).2.2.1) (fun a ha => by rw [(kX a ha).2.2.2.1];exact zero_lt_one)
    κ (fun a ha => (kX a ha).2.2.2.2) (matchingSupportCap_bounds hn hX).2.2 w m
    (fun a ha => (kZ a ha).1) (fun _ _ => rfl) (fun a ha => (kZ a ha).2.1) (fun a ha => (kZ a ha).2.2.1)
  have hr : recFamZ reservedCut O X Z X w m w=onBlocks (X∪Z) (middleProductMatching hW L j false) O := by
    funext a
    by_cases hx : a∈X
    · simpa only [recFamZ,onBlocks,mem_union,hx,true_or,ite_true] using exteriorMatchingWeight_eq hW L hX hx j
    · by_cases hz : a∈Z
      · simpa only [recFamZ,onBlocks,mem_union,hx,hz,false_or,ite_false,ite_true] using exteriorMatchingWeight_eq hW L hZ hz j
      · simp only [recFamZ,onBlocks,mem_union,hx,hz,false_or,ite_false]
  have hd : diagFamZ reservedCut O X Z X m m=matchingFullDiagonal U H L (X∪Z) j := by
    funext a
    by_cases hx : a∈X <;> by_cases hz : a∈Z <;>
      simp only [diagFamZ,matchingFullDiagonal,onBlocks,mem_union,hx,hz,true_or,false_or,ite_true,ite_false,O,m]
  rw [hr,hd] at h
  exact h

/-- The full reserved matching diagonals have the same unit square-step
price as the selected comparison diagonals on their union. -/
theorem physical_matching_full_diagonals :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (E : Finset (ScaleAtom L)), E.Nonempty → MiddleSupport E → ∀ j : Fin 2,
      diagonalIntegral (tensorLaw (matchingFullDiagonal U H L E j)) (Fₗ L B) ≤
        productSelectionMain U H L B E+c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B) := by
  obtain ⟨c,hc,ht⟩ := physical_prefix_units U H
  refine ⟨c,hc,?_⟩
  filter_upwards [ht] with L hL
  intro C hC hi B hB hY E hn hm j
  apply hL C hC hi B hB hY E _ hn
  · intro t ht
    obtain ⟨b,_,heq,_⟩ := hm _ ht
    cases heq
  · intro a ha
    simpa only [matchingFullDiagonal,onBlocks,ha,ite_true] using exteriorHalf_unit hW L hm ha j
  · intro a ha
    simp only [matchingFullDiagonal,onBlocks,ha,ite_false]

/-- Numerical lower price for the sum of the two aligned exterior
orientations on Z, with only the selected sites interpolated. -/
noncomputable def matchingExteriorCarry (L : ℕ) (B : Finset ℤ) (X Z : Finset (ScaleAtom L)) :=
  let k := matchingSupportCap L X
  max 0 ((matchingPairCarry U H L B (X∪Z)-2*k*productSelectionMain U H L B (X∪Z))/(1-k))

private theorem carry_algebra {k P E₀ E₁ A t r : ℝ} (_hk : 0 ≤ k) (hk' : k ≤ 1/2000)
    (hJ : 0 ≤ E₀+E₁) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (hp : P ≤ (1-k)*E₀+k*(A+t)+((1-k)*E₁+k*(A+t))+r) :
    max 0 ((P-2*k*A)/(1-k)) ≤ E₀+E₁+(2*t+2*r) := by
  refine max_le (add_nonneg hJ (add_nonneg (by positivity) (by positivity))) ?_
  apply (div_le_iff₀ (by linarith only [hk'] : 0<1-k)).mpr
  have hk'' : k ≤ 1/2 := hk'.trans (by norm_num)
  nlinarith only [hp,mul_le_mul_of_nonneg_right hk'' ht,mul_le_mul_of_nonneg_right hk'' hr,ht]

/-- Absolute, uniform remainder on every selected support and every exterior
set, independent of the overlap, orientation, and number of tail primes. -/
theorem physical_matching_exterior_carry (ao : Target.AhlgrenOno) (roots : TiltedPrimeRows) :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ X Z : Finset (ScaleAtom L),X.Nonempty → MiddleSupport X → MiddleSupport Z →
        matchingExteriorCarry U H L B X Z ≤ exteriorMatchingEnergy U H L B X Z 0+exteriorMatchingEnergy U H L B X Z 1+
          c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B) := by
  classical
  obtain ⟨a,ha,ht⟩ := physical_product_matching_restoration U H ao roots
  obtain ⟨b,hb,hu⟩ := physical_matching_full_diagonals U H
  let d := pairedErrorCap hW
  have hd := pairedErrorCap_nonneg hW
  refine ⟨2*b+2*(d*a),add_nonneg (mul_nonneg (by norm_num) hb) (mul_nonneg (by norm_num) (mul_nonneg hd ha)),?_⟩
  filter_upwards [ht,hu] with L hL uL
  intro C hC hi B hB hY X Z hn hX hZ
  let E := X∪Z
  let er (c : ℝ) := c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B
  have he (c : ℝ) (hc : 0 ≤ c) : 0 ≤ er c := mul_nonneg (mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ _)
  have hE : MiddleSupport E := middleSupport_union hX hZ
  have hnE : E.Nonempty := hn.mono subset_union_left
  have k := matchingSupportCap_bounds hn hX
  let κ := matchingSupportCap L X
  let P := matchingPairCarry U H L B E
  let Y := alignedMatchingEnergy U H L B E
  let J := exteriorMatchingEnergy U H L B X Z
  let Q := productSelectionMain U H L B E
  have hp : P ≤ Y 0+Y 1+d*er a := (hL C hC hi B hB hY E hnE hE).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (paired_error_le hW L E) (he a ha)))
  have hu' (j : Fin 2) : Y j ≤ (1-κ)*J j+κ*(Q+er b) :=
    (physical_matching_exterior_interpolation U H L B X Z hn hX hZ j).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (uL C hC hi B hB hY E hnE hE j) k.1))
  have hnn := add_nonneg (exteriorMatchingEnergy_nonneg U H L B X Z hX hZ 0)
    (exteriorMatchingEnergy_nonneg U H L B X Z hX hZ 1)
  have h := carry_algebra k.1 k.2.1 hnn (he b hb) (mul_nonneg hd (he a ha))
    (hp.trans (add_le_add (add_le_add (hu' 0) (hu' 1)) le_rfl))
  apply h.trans_eq
  change J 0 + J 1 + (2*er b+2*(d*er a))=_
  dsimp only [er]
  ring

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
