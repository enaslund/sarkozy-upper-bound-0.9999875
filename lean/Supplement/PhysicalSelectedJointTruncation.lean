module

public import Supplement.PhysicalSelectedJointCore
public import Supplement.PhysicalSelectedJointBackground
public import Sarkozy.EnvelopesPaper.Mean

/-! Retain the four replacement records on middle blocks, the full increment on
upper blocks, and no increment on the remaining atoms of the physical mean.
This selection is made before the positive Gram replacement and its cost. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.Structured Sarkozy.TheoremC Sarkozy.BracketEnergy
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.PaperFrame Sarkozy.FourierArithmetic
  Sarkozy.Functional Sarkozy.DensityChain Sarkozy.DensityChain2 Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper
  Sarkozy.IndexSupport Sarkozy.Comparison Sarkozy.DensityFibre Sarkozy.RecordInduction.Production
  Sarkozy.RecordExpansion Sarkozy.EnvelopesPaper

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "D" => productionData H
local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail
local notation "Fₗ" => blockLift paperM0 blocks paperTail
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP

noncomputable def jointSite {L : ℕ} : ScaleAtom L → Option Bool
  | .inl (.inr b) => some ((blockSite b).isLeft)
  | _ => none

/-- Physical matching increment used by the joint proof at this atom. -/
noncomputable def retainedMeanIncrement (left : Bool) (L : ℕ) (b : ScaleAtom L) :
    TheoremCBlock.AtomMeasure paperM0 blocks paperTail L b :=
  (jointSite b).elim 0 (fun middle => if middle then jointCoreIncrement G left L b else intervalIncrement H left none L b)

private theorem full_positive (left : Bool) (L : ℕ) (b : ScaleAtom L) :
    reservedCut.Positive (intervalIncrement H left none L b) := by
  cases left
  · exact positive_sum_records _ _ ((productionData H).ME.cR_nonneg L b)
      ((productionData H).ME.κR_pos L b) ((productionData H).ME.κR_diag L b)
  · exact positive_sum_records _ _ ((productionData H).ME.cL_nonneg L b)
      ((productionData H).ME.κL_pos L b) ((productionData H).ME.κL_diag L b)

private theorem core_facts (left : Bool) (L : ℕ) (b : ScaleAtom L) :
    let K := jointCoreIncrement G left L b
    IsPositiveRecord K ∧ reservedCut.Positive K ∧ reservedCut.Below K (intervalIncrement H left none L b) := by
  intro K
  let M := onOthers (prefixOnly G)
  let c (j) := if left then M.kL L b j else M.kR L b j
  have hc (j) : 0 ≤ c j := by
    cases left
    · exact M.kR_nonneg L b j
    · exact M.kL_nonneg L b j
  refine ⟨isPositiveRecord_sum univ _ (fun j _ => isPositiveRecord_smul (M.κK_pos L b j) (hc j)),
    positive_sum_records c _ hc (M.κK_pos L b) (M.κK_diag L b),?_⟩
  change reservedCut.Positive (intervalIncrement H left none L b - K)
  have he : intervalIncrement H left none L b = K + M.extra L b := by
    cases left
    · exact M.sum_coefR_smul L b
    · exact M.sum_coefL_smul L b
  rw [he,add_sub_cancel_left]
  exact M.extra_positive L b

/-- The selection leaves a positive residual at the reserved cut, and its actual
conductor-weighted mass is bounded by the full physical side price. -/
theorem retainedMean_facts (left : Bool) (L : ℕ) (b : ScaleAtom L) :
    let K := retainedMeanIncrement H left L b
    IsPositiveRecord K ∧ reservedCut.Positive K ∧ reservedCut.Below K (intervalIncrement H left none L b) := by
  unfold retainedMeanIncrement
  rcases jointSite b with _|(_|_)
  · exact ⟨isPositiveRecord_zero,positive_zero _,by
      change reservedCut.Positive (_ - 0)
      rw [sub_zero]
      exact full_positive H left L b⟩
  · exact ⟨intervalIncrement_positive H left none L b,full_positive H left L b,below_refl _ _⟩
  · exact core_facts H left L b

/-- Exact square-conductor charge, zero at all prefix clique and tail atoms. -/
noncomputable def retainedMeanPrice (left : Bool) (L : ℕ) (b : ScaleAtom L) : ℝ :=
  mass (retainedMeanIncrement H left L b)*((leastSquare (mods L b):ℕ):ℝ)^decay

private theorem retained_zero_moment {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] :
    RecordMoment (0 : SlotMeasure X) params.densityExponent := by
  intro h
  exact False.elim (lt_irrefl 0 h)

variable (U : UpperRecordInputs hW A) (S : MiddleSideInputs hW A ChosenMiddle.prices)

/-- All retained records attain the unit moment on the actual selected family. -/
theorem retainedMean_moment
    (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour)
      ChosenMiddle.prices) (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U S))) d)
    (left : Bool) (L : ℕ) (b : ScaleAtom L) :
    RecordMoment (retainedMeanIncrement H left L b) params.densityExponent := by
  let G₀ := refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) ChosenMiddle.prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U S)
  have hall := joint_selected_unit_sites (hMR := hMR) (hFour := hFour) U S H
  rcases b with (q|β)|j
  · exact retained_zero_moment
  · cases hs : blockSite β with
    | inl i =>
      have he : retainedMeanIncrement H left L (.inl (.inr β)) = jointCoreIncrement G₀ left L (.inl (.inr β)) := by
        simp only [retainedMeanIncrement,jointSite,hs,Sum.isLeft_inl,Option.elim_some,ite_true,G₀]
      apply recordMoment_of_variation _ (retainedMean_facts H left L (.inl (.inr β))).1.1
      rw [he]
      exact jointCoreIncrement_middle U S left L β i hs
    | inr i =>
      have he : retainedMeanIncrement H left L (.inl (.inr β)) = intervalIncrement H left none L (.inl (.inr β)) := by
        simp only [retainedMeanIncrement,jointSite,hs,Sum.isLeft_inr,Option.elim_some,Bool.false_eq_true,ite_false]
      apply recordMoment_of_variation _ (retainedMean_facts H left L (.inl (.inr β))).1.1
      rw [he]
      exact hall L _ trivial _ (intervalChange H left none L _)
  · exact retained_zero_moment

private theorem gram_lower {x y w : ℝ} (h : -w ≤ x-y) : y-w ≤ x := by linarith

/-- Lower bound for the actual mean on both sides. The factor multiplying the signed
Gram error contains only the retained middle and finite upper records. -/
theorem physical_mean_retained
    (hm : ∀ left L b,RecordMoment (retainedMeanIncrement H left L b) params.densityExponent) :
    ∃ c : ℝ, 0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ left : Bool,
      let Q := retainedMeanIncrement H left L
      let Z := barHalf (Fₗ L B)
      let M := if left then (productionData H).ME.ML else (productionData H).ME.MR
      reservedCut.form (tensorLaw fun b => (productionData H).GB.N₀ L b + Q b) Z Z -
        ((1+scaleU blockScale M₀ Qc stageTau L)*(productionData H).Y L B*(productionData H).GB.Rerr *
          (∏ b,(1+retainedMeanPrice H left L b)) + remainder c L B) ≤ energyMean Fₗ M L B) := by
  obtain ⟨c,hc,h⟩ := physical_mean_background H
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with L hL
  intro C hC hind B hB hY left Q Z M
  have hf := retainedMean_facts H left L
  have hraw (b) : mass (Q b) ≤ LargeSums.incPrice D L b := by
    have hh := (hf b).2.2.form_le (fun _ => 1)
    rw [form_one_one,form_one_one] at hh
    exact hh.trans (intervalIncrement_raw_price H left none L b)
  have hp (b) : 0 ≤ retainedMeanPrice H left L b :=
    mul_nonneg (TheoremCBlock.ComparisonData.mass_nonneg_of_nonneg (hf b).1.1) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hh := (abs_le.mp (hL C hC hind B hB hY Q _ (fun b => (hf b).1) hraw (hm left L) hp (fun _ => le_rfl))).1
  have hlo := below_tensorLaw reservedCut (fun b => (productionData H).GB.N L b +Q b)
    (fun b => (productionData H).GB.N L b + intervalIncrement H left none L b)
    (fun b => ((productionData H).GB.bracket L b).left_positive.add (hf b).2.1) (fun b => by
      change reservedCut.Positive ((_+_) - (_+_))
      rw [add_sub_add_left_eq_sub]
      exact (hf b).2.2)
  have henergy : reservedCut.form (tensorLaw fun b => (productionData H).GB.N L b+Q b) Z Z ≤ energyMean Fₗ M L B := by
    cases left <;> exact hlo.form_le Z
  exact (gram_lower hh).trans henergy

end Sarkozy.RecordInduction.Selected.Repair
