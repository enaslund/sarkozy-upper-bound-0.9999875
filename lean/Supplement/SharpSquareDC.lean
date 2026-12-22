module

public import Supplement.PhysicalSharpChild
public import Sarkozy.DensityChain.BlockDC

/-! Compare the frozen parent with its square-step model by applying the fibrewise
density comparison to the uniform CRT residue copied into every slot. -/

@[expose] public section

open Filter Finset
open scoped Topology Classical

namespace Sarkozy.RecordInduction.BlockClosing

open Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.Comparison Sarkozy.DensityFibre
  Sarkozy.DensityUpgrade Sarkozy.EnvelopeEnergiesPaper Sarkozy.EnvelopeInputsBlock
  Sarkozy.FirstStagePaper Sarkozy.GramBracketPaper Sarkozy.PartVLaws Sarkozy.Functional
  Sarkozy.FourierArithmetic Sarkozy.Structured Sarkozy.DensityChain2 Sarkozy.DensityChain
  Sarkozy.DensityDC Sarkozy.EnvelopeInputs

private noncomputable def diagonalLaw (X : Type*) [Fintype X] [Nonempty X] [DecidableEq X] :
    FiniteLaw (Slot → X) :=
  (FiniteLaw.uniform X).map (fun x _ => x)

private theorem lawVariation {X : Type*} [Fintype X] (μ : FiniteLaw (Slot → X)) :
    totalVariation μ.weight = 1 := by
  simpa only [totalVariation, abs_of_nonneg (μ.nonneg _)] using μ.total

private theorem diagonalUniform (X : Type*) [Fintype X] [Nonempty X] [DecidableEq X] :
    selectedMarginalsUniform (diagonalLaw X).weight := by
  classical
  intro v x
  have h := FiniteLaw.expect_map (FiniteLaw.uniform X) (fun t (_ : Slot) => t)
    (fun z => if z v = x then (1 : ℝ) else 0)
  change (diagonalLaw X).expect _ = _ at h
  rw [FiniteLaw.expect_uniform] at h
  simpa [lawVariation, FiniteLaw.expect, Finset.sum_filter, mul_ite,
    Function.comp_def, abs_of_nonneg ((diagonalLaw X).nonneg _)] using h

variable {Bk : Type} [Fintype Bk] [DecidableEq Bk] {blockOf : PaperJ0 → Bk}
  {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle}
  {spec : ∀ b, PaperBlockSpec blockOf b} {In : FirstStageInputs blockOf}
  {Gi : GramInputs blockOf spec}

variable (F : PhysicalRecords hW hMR hFour spec In Gi)
local notation "D" => F.toData
local notation "m" => crtModuli paperM0 (paperAtomMap blockOf) paperTail

private theorem sharpModuli (L : ℕ) (f : ∀ b, CPiece D L b) :
    ∃ q c : ℕ, ∏ b ∈ termAtoms D L f, m L b = q*c ∧ Squarefree q ∧
      IsSquare c ∧ c ≠ 0 ∧ c ≤ cliqueConstant paperM0 F.toData.S.ep ∧ q.Coprime c ∧
      (q : ℝ) ≤ firstStagePrefixModulus blockOf := by
  let Es := termAtoms D L f
  let q := atomQ (paperAtomMap blockOf) paperTail F.toData.S.pp F.toData.S.ep L
  refine (moduli_paper D paper_pairwise
    (parity_blockPaperStandingAt _ decay (by norm_num [decay]) recordIndex)
    le_rfl L (firstStagePrefixModulus blockOf) Es).resolve_right ?_
  apply not_lt_of_ge
  have h (b) : q b ≤ m L b := by
    apply Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _))
    rw [crtModuli_eq_atomQ_mul_atomC F.toData.S.m₀_eq L b]
    exact dvd_mul_right _ _
  exact_mod_cast (show (∏ b, if b ∈ Es then q b else 1) ≤ firstStagePrefixModulus blockOf by
    simpa [Finset.prod_ite_mem_eq] using
      (Finset.prod_le_prod (fun b (_ : b ∈ Es) => h b)).trans (sharpModulus_le F L f))

set_option maxHeartbeats 1200000 in
/-- The absolute parent-to-model comparison, uniformly over all sharp first-stage terms. -/
theorem sharpSquareDiagonalDC :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ L : ℕ in atTop, ∀ (A : Finset ℤ) (f : ∀ b, CPiece D L b),
      (FiniteLaw.uniform (ResidueSpace (m L))).expect (fun x =>
        |referenceEnergy (sharpModelLaw F L) (fun y =>
          unchangedInput (m L) (paperCutoff (blockScale * L)) A L
            (coordinateFreeze (m L) (termAtoms D L f) x y)) -
        referenceEnergy (sharpModelLaw F L) (fun y =>
          (squareStepModel (m L) (termAtoms D L f) x (0 : ZMod 1) A
            (Icc 1 ((blockScale * L : ℕ) : ℤ)) 0 (blockScale * L)
            (stepR (m L) (termAtoms D L f) 1)
            (blockScale * stepEll (m L) (termAtoms D L f) 1 (blockScale * L))
            (sharpChildCutoff F L f) y).re)|) ≤
          c * (L : ℝ) ^ (-(1 / 250 : ℝ)) * density (blockScale * L) A := by
  classical
  obtain ⟨C₁,C₇₁,h₁,h₇₁,H⟩ := density_dc_block_fibrewise (1/100:ℝ) (by norm_num)
  let c := dcConstant (prefixConductor (m₀ := paperM0) (paperAtomMap blockOf) F.toData.R.P5)
    Sarkozy.AnalyticStage.γ 1 (Fintype.card (ResidueSpace (blockModulus paperM0
      (paperAtomMap blockOf)))) C₁ C₇₁
  refine ⟨c, dcConstant_nonneg (by exact_mod_cast (prefixConductor_pos _ _).le)
    (by norm_num) h₁.le h₇₁.le, ?_⟩
  have hscale : 1 ≤ blockScale := by norm_num [blockScale]
  have hcl : 1 ≤ cliqueConstant paperM0 F.toData.S.ep :=
    Nat.one_le_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun i _ => NeZero.ne _)
  have hpre := (tendsto_scaleN hscale).eventually (scale_eventually_le_rpow
    (firstStagePrefixModulus blockOf) (by norm_num [stageTau] : 0 < stageTau))
  filter_upwards [eventually_scaleConditions blockScale 1 (cliqueConstant paperM0 F.toData.S.ep)
    1 0 0 hscale le_rfl hcl, hpre, eventually_ge_atTop 2] with L hsc hN hL
  intro A f
  obtain ⟨q,cl,hDE,hq,hc,hc0,hcQ,hcop,hqN⟩ := sharpModuli F L f
  let X := ResidueSpace (m L)
  let μ := diagonalLaw X
  let Es := termAtoms D L f
  let M := blockScale * L
  let g := fun (x y : X) => (squareStepModel (m L) Es x (0 : ZMod 1) A
    (Icc ((0:ℤ)+1) (0+(M:ℤ))) 0 M (stepR (m L) Es 1) (blockScale * stepEll (m L) Es 1 M)
    (sharpChildCutoff F L f) y).re
  let p := fun (x y : X) =>
    (input (m L) (paperCutoff (blockScale * L)) (Icc ((0:ℤ)+1) (0+(M:ℤ))) 1 0 A
      (coordinateFreeze (m L) Es x y)).re
  let integrand := fun (z : Slot → X) =>
    |multilinearIntegral (signedIntegral (sharpModelLaw F L).weight) (fun v => p (z v)) -
     multilinearIntegral (signedIntegral (sharpModelLaw F L).weight) (fun v => g (z v))|
  have hd := H (paperAtomMap blockOf) paperTail F.toData.R (paper_pairwise L) (F.toData.S.p_prime L)
    (F.toData.S.p_inj L) (A := A) hL hsc le_rfl Es hDE hq hc hc0 hcQ hcop (hqN.trans hN)
    μ.weight (diagonalUniform X) (fun _ => 1) (fun _ => le_rfl) (fun _ => one_dvd _)
    (fun _ _ => Nat.coprime_one_left _) (fun _ => M) (fun _ => Or.inl rfl)
    (fun _ => 0) (fun _ => 0) (fun _ => True) (fun _ => g)
    (fun _ _ _ => rfl) (fun _ h => absurd trivial h)
    (by norm_num : 0 ≤ (1/250:ℝ)) (by norm_num [Sarkozy.AnalyticStage.γ])
  rw [lawVariation, mul_one] at hd
  simp only [abs_of_nonneg (μ.nonneg _), Nat.cast_one] at hd
  change μ.expect integrand ≤ c * (L : ℝ)^(-(1/250 : ℝ)) * density M A at hd
  rw [show μ.expect integrand = (FiniteLaw.uniform X).expect
      (fun x => integrand (fun _ => x)) from FiniteLaw.expect_map _ _ _] at hd
  change (FiniteLaw.uniform X).expect (fun x =>
    |referenceEnergy _ (p x) - referenceEnergy _ (g x)|) ≤ _ at hd
  simpa only [p, g, zero_add, M, Es, unchangedInput] using hd

end Sarkozy.RecordInduction.BlockClosing
