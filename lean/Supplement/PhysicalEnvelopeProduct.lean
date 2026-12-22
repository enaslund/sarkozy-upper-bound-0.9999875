module

public import Supplement.PhysicalEnergies

/-! On the physical envelopes every subset tensor is positive at the
reserved cut. Its quadratic energy therefore equals its absolute energy.
The single tensor of sums evaluates the sum over subsets exactly, including
the errors allowed in the term formulation. -/

@[expose] public section

open Filter Finset Function
open scoped Topology BigOperators

namespace Sarkozy.RecordInduction.BlockClosing

open Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor Sarkozy.MainTarget
open Sarkozy.TheoremC Sarkozy.TheoremCBlock Sarkozy.BlockFrame Sarkozy.Comparison
open Sarkozy.IndexSupport Sarkozy.EnvelopeInputs Sarkozy.PaperFrame Sarkozy.Functional
open Sarkozy.FirstStagePaper Sarkozy.GramBracketPaper Sarkozy.PartVLaws

section Product

variable {Atom : Type} [Fintype Atom] [DecidableEq Atom]
  {X : Atom → Type} [∀ b, Fintype (X b)] [∀ b, DecidableEq (X b)]
  {J Ω : Type} [Fintype J] [Fintype Ω]

/-- The exact total energy of the product, with its finite product of prices. -/
def ProductEnergyAt (PJ : FiniteLaw J) (PΩ : FiniteLaw Ω)
    (N Q : ∀ b, ((Slot → X b) → ℝ) →ₗ[ℝ] ℝ)
    (Z : J → Ω → (reservedCut.Half → ∀ b, X b) → ℝ) (u : Atom → ℝ)
    (M B Y rem : ℝ) : Prop :=
  PJ.expect (fun j => PΩ.expect (fun ω => reservedCut.form
    (tensorLaw fun b => N b + Q b) (Z j ω) (Z j ω))) ≤
    B * M * Y * (∏ b, (1 + u b)) + rem

/-- For positive physical factors, the subset remainder budget is equivalent
to the exact total product estimate. The converse allocates each subset
its mean excess, which may have either sign. -/
theorem meanTermsAt_iff_product {PJ : FiniteLaw J} {PΩ : FiniteLaw Ω}
    {N Q : ∀ b, ((Slot → X b) → ℝ) →ₗ[ℝ] ℝ}
    {Z : J → Ω → (reservedCut.Half → ∀ b, X b) → ℝ} {u : Atom → ℝ}
    {price : J → ℝ} {B Y rem : ℝ}
    (hN : ∀ b, reservedCut.Positive (N b)) (hQ : ∀ b, reservedCut.Positive (Q b)) :
    MeanTermsAt PJ PΩ N Q Z u price B Y rem ↔
      ProductEnergyAt PJ PΩ N Q Z u (PJ.expect price) B Y rem := by
  let energy (j : J) (f : Atom → Bool) := PΩ.expect fun ω => |reservedCut.form
    (tensorLaw fun b => if f b then Q b else N b) (Z j ω) (Z j ω)|
  let predicted (j : J) (f : Atom → Bool) := B * price j * Y *
    ∏ b, (if f b then u b else 1)
  let excess (j : J) (f : Atom → Bool) := energy j f - predicted j f
  have hs (j : J) : ∑ f, energy j f = PΩ.expect (fun ω => reservedCut.form
      (tensorLaw fun b => N b + Q b) (Z j ω) (Z j ω)) := by
    change ∑ f : Atom → Bool, PΩ.expect _ = _
    rw [← FiniteLaw.expect_sum]
    apply PΩ.expect_congr
    intro ω
    rw [Sarkozy.Structured.form_tensorLaw_add_eq_sum]
    apply sum_congr rfl
    intro f _
    apply abs_of_nonneg
    apply (ReflectionCut.Positive.tensor (fun b => ?_)).nonneg
    split_ifs <;> first | exact hQ b | exact hN b
  have hprod : (∑ f : Atom → Bool, ∏ b, (if f b then u b else 1)) = ∏ b, (1 + u b) := by
    rw [← Fintype.prod_sum (fun b (i : Bool) => if i then u b else 1)]
    exact prod_congr rfl fun b _ => by rw [Fintype.sum_bool]; simp [add_comm]
  have hpred (j : J) : ∑ f, predicted j f = B * price j * Y * (∏ b, (1 + u b)) := by
    simp only [predicted, ← mul_sum, hprod]
  have hmean : PJ.expect (fun j => ∑ f, excess j f) =
      PJ.expect (fun j => PΩ.expect (fun ω => reservedCut.form
        (tensorLaw fun b => N b + Q b) (Z j ω) (Z j ω))) -
        B * PJ.expect price * Y * (∏ b, (1 + u b)) := by
    simp only [excess, sum_sub_distrib, hs, hpred, FiniteLaw.expect_sub,
      FiniteLaw.expect_mul_const, FiniteLaw.expect_const_mul]
  constructor
  · rintro ⟨r, hr, hsum⟩
    have h : PJ.expect (fun j => ∑ f, excess j f) ≤ rem := by
      refine (BracketEnergy.expect_le_of_support PJ _ _ ?_).trans hsum
      intro j hj
      exact sum_le_sum fun f _ => sub_le_iff_le_add'.mpr (hr j hj f)
    rw [hmean] at h
    exact sub_le_iff_le_add'.mp h
  · intro h
    refine ⟨excess, fun j _ f => ?_, ?_⟩
    · change energy j f ≤ predicted j f + (energy j f - predicted j f)
      linarith
    · rw [hmean]
      exact sub_le_iff_le_add'.mpr h

end Product

variable {Bk : Type} [Fintype Bk] [DecidableEq Bk] {blockOf : PaperJ0 → Bk}
  {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle}
  {spec : ∀ b, PaperBlockSpec blockOf b} {In : FirstStageInputs blockOf}
  {Gi : GramInputs blockOf spec}

variable (F : PhysicalRecords hW hMR hFour spec In Gi)

local notation "D" => F.toData
local notation "hc" => index_coprime_block F.toData
local notation "Iavg" => FiniteLaw.uniform PhysicalQueryIndices

open Sarkozy.TheoremCBlock.Structured (envIncL envIncR envPriceL envPriceR revealL revealR
  wrapInc wrapPrice)

private theorem bracket_positive (L : ℕ) (b : _) : reservedCut.Positive (F.toData.GB.N L b) :=
  (F.toData.GB.bracket L b).left_positive

private theorem matching_left_positive (L : ℕ) (b : _) : reservedCut.Positive (envIncL D L b) :=
  ReflectionCut.Positive.sum univ (fun i _ =>
    (EnvelopesPaper.positive_of_nonneg_diagonal (F.toData.ME.κL_pos L b i).1
      (F.toData.ME.κL_diag L b i)).smul (F.toData.ME.cL_nonneg L b i))

private theorem matching_right_positive (L : ℕ) (b : _) : reservedCut.Positive (envIncR D L b) :=
  ReflectionCut.Positive.sum univ (fun i _ =>
    (EnvelopesPaper.positive_of_nonneg_diagonal (F.toData.ME.κR_pos L b i).1
      (F.toData.ME.κR_diag L b i)).smul (F.toData.ME.cR_nonneg L b i))

private theorem wrapping_positive (L : ℕ) (b : _) : reservedCut.Positive (wrapInc D L b) :=
  ReflectionCut.Positive.sum univ (fun t _ =>
    (F.toData.CL.bracket L b t .sym).left_positive.add (F.toData.CL.bracket L b t .skew).left_positive)

/-- The two exact uniform inclusion energies, using the common conductor moment. -/
def PhysicalRecords.UniformProductEnergies : Prop :=
  ∃ z : ℕ → ℝ, (∀ L, 0 ≤ z L) ∧ Tendsto z atTop (𝓝 0) ∧ ∃ c : ℝ, 0 ≤ c ∧
    Param.AtCounterexamples params F.toData.Y (fun L A =>
      ProductEnergyAt physicalQueryLaw Iavg (F.toData.GB.N L) (envIncL D L) (revealL hc D L A)
        (envPriceL D L) (paperRIAt decay ^ Fintype.card Chamber)
        (F.toData.B + z L) (F.toData.Y L A) (remainder c L A) ∧
      ProductEnergyAt physicalQueryLaw Iavg (F.toData.GB.N L) (envIncR D L) (revealR hc D L A)
        (envPriceR D L) (paperRIAt decay ^ Fintype.card Chamber)
        (F.toData.B + z L) (F.toData.Y L A) (remainder c L A))

/-- The two exact wrapping energies at each nonempty set of active queries. -/
def PhysicalRecords.FixedProductEnergies : Prop :=
  ∃ z : ℕ → ℝ, (∀ L, 0 ≤ z L) ∧ Tendsto z atTop (𝓝 0) ∧ ∃ c : ℝ, 0 ≤ c ∧
    Param.AtCounterexamples params F.toData.Y (fun L A => ∀ S : Finset Chamber, S ≠ ∅ →
      ProductEnergyAt physicalQueryLaw Iavg (F.toData.GB.N L) (wrapInc D L)
        (fun j => queryReveal (fun (_ : Chamber) => coordChain blockScale paperPr paperH) j
          (wrapSourceHalf paperM0 (paperAtomMap blockOf) paperTail paperPr paperH hc F.toData.S.Q.u L A S))
        (wrapPrice D L) (fixedIntervalFactor D ^ S.card) (F.toData.B + z L) (F.toData.Y L A) (remainder c L A) ∧
      ProductEnergyAt physicalQueryLaw Iavg (F.toData.GB.N L) (wrapInc D L)
        (fun j => queryReveal (fun (_ : Chamber) => coordChain blockScale paperPr paperH) j
          (wrapTargetHalf paperM0 (paperAtomMap blockOf) paperTail paperPr paperH hc F.toData.S.Q.w L A S))
        (wrapPrice D L) (fixedIntervalFactor D ^ S.card) (F.toData.B + z L) (F.toData.Y L A) (remainder c L A))

theorem PhysicalRecords.uniformTerms_iff_product : F.UniformTerms ↔ F.UniformProductEnergies := by
  have left (L A B Y rem) := meanTermsAt_iff_product (PJ := physicalQueryLaw) (PΩ := Iavg)
    (Z := revealL hc D L A) (price := conductorPrice paperPr paperH (decay/36))
    (u := envPriceL D L) (B := B) (Y := Y) (rem := rem)
    (bracket_positive F L) (matching_left_positive F L)
  have right (L A B Y rem) := meanTermsAt_iff_product (PJ := physicalQueryLaw) (PΩ := Iavg)
    (Z := revealR hc D L A) (price := conductorPrice paperPr paperH (decay/36))
    (u := envPriceR D L) (B := B) (Y := Y) (rem := rem)
    (bracket_positive F L) (matching_right_positive F L)
  simp only [physicalUniformMoment] at left right
  constructor <;> rintro ⟨z,hz,hzt,c,hc₀,H⟩ <;> refine ⟨z,hz,hzt,c,hc₀,?_⟩ <;>
    filter_upwards [H] with L hL <;> intro C hC hind A hA hY <;>
    obtain ⟨hs,ht⟩ := hL C hC hind A hA hY
  · exact ⟨(left L A _ _ _).mp hs, (right L A _ _ _).mp ht⟩
  · exact ⟨(left L A _ _ _).mpr hs, (right L A _ _ _).mpr ht⟩

theorem PhysicalRecords.fixedTerms_iff_product : F.FixedTerms ↔ F.FixedProductEnergies := by
  unfold PhysicalRecords.FixedTerms PhysicalRecords.FixedProductEnergies
  simp only [meanTermsAt_iff_product (bracket_positive F _) (wrapping_positive F _), physicalFixedMoment]
  rfl

end Sarkozy.RecordInduction.BlockClosing
