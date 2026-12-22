module

public import Supplement.PhysicalSelectedJointNativeE1

/-! The native class variance gain from the single remaining chamber-restoration
estimate. All E1 diagonals and all local record laws are evaluated internally. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.TheoremC Sarkozy.BlockFrame
  Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.BlockSpecPaper Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor
  Sarkozy.RecordInduction.BlockClosing Sarkozy.Comparison Sarkozy.OpsVariance Sarkozy.Variance Sarkozy.ClassInputsPaper
  Sarkozy.ClassBoundsPaper Sarkozy.EnvelopeSteps Sarkozy.Functional Sarkozy.MainTarget Sarkozy.PaperFrame
  Sarkozy.FourierArithmetic Sarkozy.Structured Sarkozy.DensityChain Sarkozy.DensityChain2 Sarkozy.DensityFibre Sarkozy.IndexSupport
open scoped Topology

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) {G : Refinement (U.toPrefix (hMR := hMR) (hFour := hFour) ChosenMiddle.prices).toFamily}
  {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (I := (U.toPrefix (hMR := hMR) (hFour := hFour) ChosenMiddle.prices).toFamily)
    (prefixOnly (I := U.toPrefix (hMR := hMR) (hFour := hFour) ChosenMiddle.prices) G) d)

local notation "blocks" => paperAtomMap blockMap
local notation "Fₗ" => blockLift paperM0 blocks paperTail
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP

noncomputable def nativeOldWeight (L : ℕ) (ω : Choice ((productionData H).CL.T L)) (b : ScaleAtom L) :
    (Slot → BlockFrame.BlockLabel paperM0 blocks paperTail L b) → ℝ :=
  (ω b).elim 0 (fun te => (nativeVariancePool (hMR := hMR) (hFour := hFour) U L b).weight te.1)

noncomputable def nativeWordCap (L : ℕ) (ω : Choice ((productionData H).CL.T L)) (b : ScaleAtom L) : ℝ :=
  (ω b).elim 0 (fun te => (nativeVariancePool (hMR := hMR) (hFour := hFour) U L b).cap te.1)

theorem nativeWordCap_le {L : ℕ} {ω : Choice ((productionData H).CL.T L)}
    (hw : NativeVarianceWord (hMR := hMR) (hFour := hFour) U L ω) (b : ScaleAtom L) :
    nativeWordCap U H L ω b ≤ 1/2000 := by
  unfold nativeWordCap
  rcases ht : ω b with _|⟨t,e⟩
  · norm_num
  · exact (nativeVariancePool (hMR := hMR) (hFour := hFour) U L b).cap_le t (hw b t e ht)

/-- The unperturbed fold/matching energy to be supplied by the appropriate chamber
restoration. The weight of each selected tag is the actual emitted old graph law. -/
noncomputable def nativeOldEnergy (L : ℕ) (B : Finset ℤ) (X : Finset (ScaleAtom L))
    (ω : Choice ((productionData H).CL.T L)) : ℝ :=
  diagonalIntegral (tensorLaw (recFam reservedCut ((productionData H).R.law paperTail L) X X
    (nativeOldWeight U H L ω) (envM (productionData H) L ω))) (Fₗ L B)

/-- Uniform over all eligible classes on common support and at one raw price. After a
restoration to level l−z, this gives the promised lower bound on the independent
half-law energy with the positive Gram background. -/
theorem nativeClassGain :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (R : Finset (Choice ((productionData H).CL.T L))) (X : Finset (ScaleAtom L)),
      R.Nonempty → (∀ ω ∈ R,IsSelection ω ∧ NativeVarianceWord (hMR := hMR) (hFour := hFour) U L ω ∧ Choice.support ω = X) →
      ∀ (γ k C l z : ℝ), (∀ ω ∈ R,monomial ((productionData H).CL.πt L) ω = γ) →
      0 ≤ k → k < 1 → (∀ ω ∈ R,∀ b ∈ X,nativeWordCap U H L ω b ≤ k) →
      (∏ b ∈ X,TheoremCBlock.selectionFactor decay paperTail (productionData H).S.selPre L b) ≤ C → 0 ≤ z →
      (l-z)*(productionData H).Y L B*R.card ≤ ∑ ω ∈ R,nativeOldEnergy U H L B X ω →
      (gainBar l C k - (z+k*scaleU blockScale M₀ Qc stageTau L)/(1-k)) *
        (∑ ω ∈ R,monomial ((productionData H).CL.π L) ω)*(productionData H).Y L B -
        γ*(k/(1-k))*((R.card:ℝ)*(c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B)) ≤
      ∑ ω ∈ R,monomial ((productionData H).CL.πt L) ω * varJ0 (productionData H) L B ω (envM (productionData H) L ω)) := by
  classical
  obtain ⟨c,hc,ht⟩ := nativeReferenceDiagonal_bound U H
  refine ⟨c,hc,?_⟩
  filter_upwards [ht] with L hL
  intro C₀ hC₀ hi B hB hY R X hR hsel γ k C l z hγ hk₀ hk₁ hk hC hz hrest
  let err := c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B
  have herr : 0 ≤ err := mul_nonneg (mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ _)
  have hrec (ω) (hω : ω ∈ R) (b) (_ : b ∈ X) (t e) (hωb : ω b = some (t,e)) :
      RecordLawIs (nativeOldWeight U H L ω b) ((productionData H).CL.D L b t) (nativeWordCap U H L ω b) := by
    simp only [nativeOldWeight,nativeWordCap,hωb,Option.elim_some]
    exact (nativeVariancePool (hMR := hMR) (hFour := hFour) U L b).record t ((hsel ω hω).2.1 b t e hωb)
  have hE1 (ω) (hω : ω ∈ R) := hL C₀ hC₀ hi B hB hY ω (hsel ω hω).1 (hsel ω hω).2.1
  have hX : 1 ≤ ∏ b ∈ X, TheoremCBlock.selectionFactor decay paperTail (productionData H).S.selPre L b := by
    calc (1:ℝ) = ∏ _b ∈ X,(1:ℝ) := by simp
         _ ≤ _ := prod_le_prod₀ (fun _ _ => zero_le_one)
           (fun b _ => (productionData H).one_le_selectionFactor (by norm_num [decay]) L b)
  have hp := hres_of_recordLaws (D := productionData H) R hR X (fun ω hω => (hsel ω hω).2.2) hγ
    (nativeOldWeight U H L) (nativeWordCap U H L) hrec hk₀ hk₁ hk (fun _ => err) (fun _ _ => herr)
    (Param.counterexample_pos params hC₀ hY).le hX hC hz (scaleU_nonneg blockScale M₀ Qc stageTau L)
    le_rfl hrest (fun ω hω => by
      have hx := hE1 ω hω
      dsimp only [nativeReferenceDiagonal] at hx
      rw [(hsel ω hω).2.2] at hx
      exact hx)
  simpa only [sum_const,nsmul_eq_mul] using hp

end Sarkozy.RecordInduction.Selected.Repair
