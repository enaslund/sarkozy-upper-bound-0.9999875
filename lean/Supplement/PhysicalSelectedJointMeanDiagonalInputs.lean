module

public import Supplement.PhysicalSelectedJointMeanSupport
public import Supplement.PhysicalSelectedJointRootProducts

/-! Uniform marginals and unit insertion moments for each actual comparison
diagonal and for the full generic polarization law in a mean fibre. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PartVRecords Sarkozy.Labellings Sarkozy.TheoremC
  Sarkozy.Comparison Sarkozy.Structured Sarkozy.RecordExpansion Sarkozy.EnvelopeEnergiesPaper
  Sarkozy.MiddleComparison Sarkozy.SignedComponents Sarkozy.BlockFrame Sarkozy.BlockSpecPaper Sarkozy.FirstStagePaper
  Sarkozy.DensityUpgrade Sarkozy.DensityChain Sarkozy.MiddleRecords Sarkozy.CancellationSteps Sarkozy.MainAnchor
  Sarkozy.MiddleRefinement Sarkozy.RecordInduction.Production Sarkozy.MainTarget ChosenMiddle

set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192

theorem physical_mean_diagonal_law (w : Target.Weil) (b : Blk) (i : Fin 33) (m : MidIdx)
    (hL : m.2.1≠.L) (hC : m.2.1≠.C) :
    let μ := middleDiagonal (jointFrame b i (blockNonempty w b)).F m
    HasUniformMarginals μ ∧ MixedLpBound μ (72/params.densityExponent) 1 := by
  intro μ
  let hn := blockNonempty w b
  let rootLaw := (root i).law (primes b) hn
  have h64 (j) : 64≤primes b j := (by decide : 64≤Q3).trans (blockPrimes_mod_ge b j).2
  exact ⟨middle_diagonal_uniform (primes b) hn rootLaw m hL,
    (middle_diagonal_L66 (primes b) hn rootLaw h64 m hL hC).mono_exponent zero_le_one (by norm_num)
      (by norm_num [params,blockGateTheta])⟩

theorem physical_mean_diagonal_unit (w : Target.Weil) (b : Blk) (i : Fin 33) (t : PType) (φ : t.Pat)
    (hL : t≠.L) (hC : t≠.C) : UnitInsertion (env (jointFrame b i (blockNonempty w b)).F (true,⟨t,φ⟩)) := by
  let h := physical_mean_diagonal_law w b i (true,⟨t,φ⟩) hL hC
  rw [middle_diagonal_eq]
  exact UnitInsertion.of_law _ h.1 h.2

private def genericPattern (j : Fin 2) : PType.Pat .R := if j=0 then (0,0) else (1,1)

noncomputable def genericMeanWeight {X : Type} [Fintype X] [DecidableEq X] (D : FrameData X) :=
  D.P⁻¹*((D.I.f₁+D.I.h₁)*D.r)*(D.W.v .D*D.r^2)

private theorem genericMeanFrame {X : Type} [Fintype X] [DecidableEq X] (D : FrameData X) :
    D.P⁻¹ • D.Gpol=∑ j : Fin 2,genericMeanWeight D • D.diag .R (genericPattern j) := by
  rw [Fin.sum_univ_two]
  simp only [FrameData.Gpol,FrameData.Ge,FrameData.Go,smul_add,smul_smul,genericMeanWeight,genericPattern,
    ite_true,one_ne_zero,ite_false,mul_assoc]

/-- The generic law is the physical positive sum of two one-layer rectangular
records, so its own mass is its only variation multiplier in the diagonal bound. -/
theorem physical_generic_mean_moment (w : Target.Weil) (b : Blk) (i : Fin 33) :
    let D := jointFrame b i (blockNonempty w b)
    let K := D.P⁻¹ • D.Gpol
    IsPositiveRecord K ∧ (∀ hv : 0 < totalVariation (lawDensity K),MixedLpBound (variationLaw _ hv) (72/params.densityExponent) 1) ∧
      mass K=2*genericMeanWeight D := by
  intro D K
  let coeff := fun _ : Fin 2 => genericMeanWeight D
  let μ (j : Fin 2) := middleDiagonal D.F (false,⟨.R,genericPattern j⟩)
  have hw := pieceInputs_nonneg i
  have hκ : 0≤genericMeanWeight D := mul_nonneg (mul_nonneg (inv_nonneg.mpr D.P_pos.le)
    (mul_nonneg (add_nonneg hw.2.2.1 hw.2.2.2.2.1) D.r_nonneg)) (mul_nonneg (D.W.v_nonneg .D) (sq_nonneg _))
  have h (j : Fin 2) := physical_mean_diagonal_law w b i (false,⟨.R,genericPattern j⟩) (by change PType.R≠.L;decide) (by change PType.R≠.C;decide)
  have he : K=tildeMeasure coeff μ := genericMeanFrame D
  refine ⟨?_,?_,?_⟩
  · rw [he]
    exact isPositiveRecord_sum univ _ fun j _ => isPositiveRecord_smul (isPositiveRecord_signedIntegral (μ j) (h j).1) hκ
  · intro hv
    obtain ⟨hp,e⟩ := variation_eq_weightedCompletion K coeff (fun _ => hκ) μ he hv
    rw [e]
    have hv' := mixedLpBound_mixture (normWeights coeff (fun _ => hκ) hp) μ (72/params.densityExponent) (fun _ => 1) (fun j => (h j).2)
    rwa [FiniteLaw.expect_const] at hv'
  · rw [he]
    change tildeMeasure coeff μ (fun _ => 1)=_
    rw [tildeMeasure_mass,Fin.sum_univ_two,two_mul]
    
end Sarkozy.RecordInduction.Selected.Repair
