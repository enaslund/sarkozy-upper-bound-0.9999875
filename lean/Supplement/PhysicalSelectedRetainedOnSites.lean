module

public import Supplement.PhysicalSelectedJointRetained

/-! Reserved Gram records and retained mean increments on a prescribed set of sites. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.Structured Sarkozy.TheoremC Sarkozy.BracketEnergy
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.PaperFrame Sarkozy.FourierArithmetic
  Sarkozy.Functional Sarkozy.DensityChain Sarkozy.DensityChain2 Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper
  Sarkozy.IndexSupport Sarkozy.Comparison Sarkozy.DensityFibre Sarkozy.RecordInduction.Production
  Sarkozy.RecordExpansion Sarkozy.EnvelopesPaper
open scoped Topology BigOperators
set_option exponentiation.threshold 1024
set_option maxRecDepth 16384

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "D" => productionData H
local notation "blocks" => paperAtomMap blockMap
local notation "Fₗ" => blockLift paperM0 blocks paperTail
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP

noncomputable def retainedOnRecord (left : Bool) (L : ℕ) (S : Finset (ScaleAtom L)) (b : ScaleAtom L) :
    ((D).GB.Iu L b ⊕ RetainedIndex H L b) → TheoremCBlock.AtomMeasure paperM0 blocks paperTail L b :=
  Sum.elim ((D).GB.κu L b) (fun i => if b∈S then retainedMeanEntry H left L b i else 0)

noncomputable def retainedOnCredit (left : Bool) (L : ℕ) (B : Finset ℤ) (S : Finset (ScaleAtom L)) : ℝ :=
  taggedCredit ((D).R.law paperTail L) (fun _ => 0) (retainedOnRecord H left L S) (barHalf (Fₗ L B))

theorem retainedOnExpansion (left : Bool) (L : ℕ) (B : Finset ℤ) (S : Finset (ScaleAtom L)) :
    diagonalIntegral (tensorLaw fun b => (D).GB.N₀ L b+
        (if b∈S then retainedMeanIncrement H left L b else 0)) (Fₗ L B)
      =(D).Y L B+retainedOnCredit H left L B S := by
  let μ := (D).R.law paperTail L
  let N := (D).GB.N₀ L
  let Q (b : ScaleAtom L) := if b∈S then retainedMeanIncrement H left L b else 0
  have he (b) : (N b+Q b)-μ b = ∑ i,retainedOnRecord H left L S b i := by
    rw [Fintype.sum_sum_type]
    simp only [retainedOnRecord,Sum.elim_inl,Sum.elim_inr,←(D).GB.N₀_sub]
    change (N b+Q b)-μ b = (N b-μ b)+_
    by_cases h : b∈S
    · simp only [Q,ite_eq_left h,retainedMeanEntry_sum]
      abel
    · simp only [Q,ite_eq_right h,sum_const_zero,add_zero]
  have v := tagged_expansion μ (fun b => N b+Q b) (fun _ => 0) (retainedOnRecord H left L S) he (barHalf (Fₗ L B))
  simp only [add_zero] at v
  rw [←form_barHalf_eq_diagonal]
  exact v

theorem retainedOnExpansion_of (left : Bool) (L : ℕ) (B : Finset ℤ) (S : Finset (ScaleAtom L))
    (Q : ∀ b,TheoremCBlock.AtomMeasure paperM0 blocks paperTail L b)
    (h : ∀ b,Q b=if b∈S then retainedMeanIncrement H left L b else 0) :
    diagonalIntegral (tensorLaw fun b => (D).GB.N₀ L b+Q b) (Fₗ L B)
      =(D).Y L B+retainedOnCredit H left L B S := by
  rw [funext h]
  exact retainedOnExpansion H left L B S

theorem retainedOnCredit_nonneg (left : Bool) (L : ℕ) (B : Finset ℤ) (S : Finset (ScaleAtom L)) :
    0≤retainedOnCredit H left L B S := by
  apply taggedCredit_nonneg _ _ _ (fun b => (D).law_positive (Or.inr (Or.inr rfl)) L b)
    (fun _ => positive_zero _) _ _
  intro b j
  rcases j with i|i
  · exact positive_of_nonneg_diagonal ((D).GB.κu_pos L b i).1 ((D).GB.κu_diag L b i)
  · change reservedCut.Positive (if b∈S then retainedMeanEntry H left L b i else 0)
    split
    · exact retainedMeanEntry_positive H left L b i
    · exact positive_zero _

end Sarkozy.RecordInduction.Selected.Repair
