module

public import Sarkozy.Param.PaperMain
public import Sarkozy.Param.Anchor

/-!
# The conditional endgame at the published density exponent

The paper uses ϑ = 1014587/1000000 in both the induction and the wrapping
cost. The baseline theorem continues to use ϑ = 1. This module reuses the
parametric induction, the common primitive totals and the reference-law moment
bounds. Its closing estimates are hypotheses at the published parameters.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace Sarkozy.RecordInduction

open Sarkozy.Certificates Sarkozy.Functional Sarkozy.FourierArithmetic
open Sarkozy.Comparison (PrimitiveLedger jointTheta paperLaw primeTailLaw_mixed
  expSplusInterval expSminusInterval expTInterval expSplusBounds)

/-- The scale, decay and error exponents agree with the baseline. -/
noncomputable def params : Param.Params :=
  { Param.Params.paper with densityExponent := 1014587 / 1000000 }

theorem params_valid : params.Valid := by
  apply Param.Params.InPaperRange.valid
  · constructor <;> norm_num [params, Param.Params.paper, Param.Params.ofDecay, decay,
      cancellationDecay, momentSlack]
  · norm_num [params, Param.Params.paper, Param.Params.ofDecay, blockScale]

theorem saving_eq : params.saving = Target.epsPaper := by
  norm_num [Param.Params.saving, params, Param.Params.paper, Param.Params.ofDecay,
    slots, decay, Target.epsPaper]

/-- The real-valued wrap factor in the final ledger. -/
noncomputable def wrapFactor : ℝ := (blockScale : ℝ) ^ (-1 + params.densityExponent / 36)

noncomputable def wrapCost (l : PrimitiveLedger) : ℝ :=
  l.B * Real.exp (l.S + l.A) * ((1 + l.R_I / 2 * wrapFactor) ^ 6 - 1)

def expWrapInterval : Interval := ⟨(13616044605505459 / 8000000000000000000000), (212750696961022797 / 125000000000000000000000)⟩
def expWrapWitness : ExpWitness := ⟨14, 28, (387191472795490041389481 / 1000000000000000000000000), (193595736397745020694741 / 500000000000000000000000)⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem expWrapValid : expWrapWitness.Valid (-478213317066814319944348807 / 36000000000000000000000000) expWrapInterval := by
  norm_num [ExpWitness.Valid, expWrapWitness, expWrapInterval, expSeries, expRemainder,
    Finset.sum_range_succ, Nat.factorial]

theorem expWrapBounds : expWrapInterval.Contains (Real.exp ((-478213317066814319944348807 / 36000000000000000000000000) : ℝ)) := by
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_neg, Rat.cast_one] using
    ExpWitness.sound expWrapValid

theorem wrapFactor_pos : 0 < wrapFactor :=
  Real.rpow_pos_of_pos (by norm_num [blockScale]) _

theorem wrapFactor_le : wrapFactor ≤ (expWrapInterval.hi : ℝ) := by
  have hK : (0 : ℝ) < (blockScale : ℝ) := by norm_num [blockScale]
  have hy : (-1 + params.densityExponent / 36 : ℝ) < 0 := by norm_num [params]
  have hlog := log_blockScale_bounds.1
  unfold wrapFactor
  rw [Real.rpow_def_of_pos hK]
  have hmul : Real.log (blockScale : ℝ) * (-1 + params.densityExponent / 36) ≤
      ((logBlockInterval.lo : ℚ) : ℝ) * (-1 + params.densityExponent / 36) :=
    mul_le_mul_of_nonpos_right hlog hy.le
  refine (Real.exp_le_exp.mpr hmul).trans ?_
  have hb := expWrapBounds.2
  have heq : ((logBlockInterval.lo : ℚ) : ℝ) * (-1 + params.densityExponent / 36) =
      (((-34985413 / 36000000 : ℚ) * (13668934451818942939 / 1000000000000000000 : ℚ) : ℚ) : ℝ) := by
    simp only [logBlockInterval, params]
    push_cast
    ring
  rw [heq]
  refine le_of_eq_of_le ?_ hb
  congr 1
  push_cast
  ring

theorem wrapCost_le (l : PrimitiveLedger) (h : l.Bounds) :
    wrapCost l ≤ 2.373803797078 * (expSplusInterval.hi : ℝ) *
      ((1 + 1.252937308029 / 2 * (expWrapInterval.hi : ℝ)) ^ 6 - 1) := by
  have hSA : Real.exp (l.S + l.A) ≤ (expSplusInterval.hi : ℝ) := by
    have hb := expSplusBounds.2
    refine (Real.exp_le_exp.mpr (add_le_add h.S_le h.A_le)).trans (le_of_eq_of_le ?_ hb)
    congr 1
    norm_num
  have hw0 := wrapFactor_pos
  have hw := wrapFactor_le
  have hx0 : 0 ≤ l.R_I / 2 * wrapFactor := mul_nonneg (by linarith [h.R_I_nonneg]) hw0.le
  have hx : l.R_I / 2 * wrapFactor ≤ 1.252937308029 / 2 * (expWrapInterval.hi : ℝ) :=
    mul_le_mul (by linarith [h.R_I_le]) hw hw0.le (by norm_num)
  have hpow : (1 + l.R_I / 2 * wrapFactor) ^ 6 - 1 ≤
      (1 + 1.252937308029 / 2 * (expWrapInterval.hi : ℝ)) ^ 6 - 1 :=
    sub_le_sub_right (pow_le_pow_left₀ (by linarith) (by linarith) 6) 1
  have hpow0 : 0 ≤ (1 + l.R_I / 2 * wrapFactor) ^ 6 - 1 := by
    have := one_le_pow₀ (n := 6) (show (1 : ℝ) ≤ 1 + l.R_I / 2 * wrapFactor by linarith)
    linarith
  unfold wrapCost
  have h1 := mul_le_mul h.B_le hSA (Real.exp_pos _).le (by norm_num)
  exact mul_le_mul h1 hpow hpow0 (by simp only [expSplusInterval]; norm_num)

/-- The rounded primitive bounds imply a strict margin at the upgraded wrap factor. -/
theorem jointTheta_lt_cap (l : PrimitiveLedger) (h : l.Bounds) :
    jointTheta 6 l.L₀ l.J (wrapCost l) l.jointConstant < closingCap := by
  have hE := l.E_le h
  have hJ := l.J_le h
  have hW := wrapCost_le l h
  have hbound : (63 / 64 : ℝ) * (0.000507024733 + (2.373803797078 *
        (((expSplusInterval.hi : ℝ) + expSminusInterval.hi) / 2 - 1) - 0.495667577473)) +
      2.373803797078 * (expTInterval.hi : ℝ) * (1.252937308029 / 2) ^ 6 +
      2.373803797078 * (expSplusInterval.hi : ℝ) *
        ((1 + 1.252937308029 / 2 * (expWrapInterval.hi : ℝ)) ^ 6 - 1) +
      (1 - 1.529526120248) / 64 -
      (0.007949257298 + 0.013289595166 + 0.006920381923 + 0.000788314597) -
      0.000716967431 + 0.000000070807 < closingCap := by
    simp only [expSplusInterval, expSminusInterval, expTInterval, expWrapInterval, closingCap]
    norm_num
  rw [show jointTheta 6 l.L₀ l.J (wrapCost l) l.jointConstant =
    (63 / 64 : ℝ) * (l.L₀ + l.E) + l.J + wrapCost l + (1 - l.m₁) / 64 -
    (l.deltaAlpha + l.deltaMatching + l.deltaOdd + l.deltaEven) - l.deltaUpper + l.upperError by
      unfold jointTheta PrimitiveLedger.jointConstant
      norm_num
      ring]
  linarith [h.L₀_le, h.m₁_ge, h.deltaAlpha_ge, h.deltaMatching_ge, h.deltaOdd_ge,
    h.deltaEven_ge, h.deltaUpper_ge, h.upperError_le]

variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (m₀ : J₀ → ℕ) [∀ i, NeZero (m₀ i)]
  {J : ℕ → Type} [∀ L, Fintype (J L)] [∀ L, DecidableEq (J L)] (p : ∀ L, J L → ℕ)
  [∀ L j, NeZero (p L j)]

/-- The physical-law moment hypotheses and the five robust estimates give the
published saving for any six-query closing number below one. -/
theorem paper_powerSavingBound_at_jointTheta
    (hp : ∀ L j, (p L j).Prime)
    (hinj : ∀ L, Function.Injective (p L))
    (μ₀ : FiniteLaw (Slot → ResidueSpace m₀))
    (μp : ∀ (q : ℕ) [NeZero q], FiniteLaw (Slot → ZMod q))
    (hm₀ : HasUniformMarginals μ₀) (hp₀ : SlotReflectionPositive (signedIntegral μ₀.weight))
    (hmp : ∀ (q : ℕ) [NeZero q], q.Prime → HasUniformMarginals (μp q))
    (hpp : ∀ (q : ℕ) [NeZero q], q.Prime → SlotReflectionPositive (signedIntegral (μp q).weight))
    (hunit : ∃ p₀ : ℕ, ∀ (q : ℕ) [NeZero q], q.Prime → p₀ ≤ q → MixedLpBound (μp q) 36 1)
    {L₀ Jn W H : ℝ} (hclose : jointTheta 6 L₀ Jn W H < 1)
    (e : Param.ClosingEstimates params (prefixedFunctional m₀ p (paperLaw m₀ p μ₀ μp)) 6
      L₀ Jn W H) :
    Target.SarkozyBound Target.epsPaper := by
  classical
  obtain ⟨p₀, hp₀unit⟩ := hunit
  set law := paperLaw m₀ p μ₀ μp
  set model := paperPrefixedModel m₀ p law
  -- The estimates for the paper's functional are estimates for the model's energy.
  have hY : ∀ L A, Admissible (params.blockScale * L) A →
      prefixedFunctional m₀ p law L A = model.toFourierModel.energy L A :=
    fun L A hA => (paperPrefixedModel_energy m₀ p hp law L hA.1).symm
  have e' : Param.ClosingEstimates params model.toFourierModel.energy 6 L₀ Jn W H :=
    e.transfer hY
  set Ct : ℝ := ((p₀ : ℝ) ^ 2) ^ p₀
  set C₀ : ℝ := (Fintype.card (ResidueSpace m₀) : ℝ) ^ ((Fintype.card Slot : ℝ) / 36)
  have hC₀ : 0 ≤ C₀ := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hCt : 0 ≤ Ct := pow_nonneg (sq_nonneg _) _
  have hmixed : ∀ L : ℕ, 1 ≤ L → MixedLpBound (model.law L) 36 (1 + C₀ * Ct) := by
    intro L _
    have h := (mixedLpBound_finite_alphabet μ₀ (p := 36) (by norm_num)).slotProduct
      (primeTailLaw_mixed p hinj μp p₀ hp₀unit hp L) hCt (by norm_num)
    exact h.mono_constant (by linarith)
  have hm : ∀ L : ℕ, 1 ≤ L → HasUniformMarginals (model.law L) := by
    intro L _
    exact hm₀.slotProduct (tensor_uniform_marginals _ fun j => hmp _ (hp L j))
  have hrp : ∀ L : ℕ, 1 ≤ L → SlotReflectionPositive (signedIntegral (model.law L).weight) := by
    intro L _
    exact slotReflectionPositive_slotProduct hp₀ (tensor_slot_reflection_positive _ fun j =>
      hpp _ (hp L j))
  have hprefix : (1 : AddChar (ResidueSpace m₀) ℂ) ∈ model.prefixSet :=
    mem_image.mpr ⟨0, mem_univ _, productCharacter_zero m₀⟩
  have hzero : ∀ L : ℕ, 1 ≤ L → (∅ : Finset (J L)) ∈ model.supports L 1 := by
    intro L hL
    have hN : 1 ≤ blockScale * L :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by norm_num [blockScale]) (by omega))
    simp only [model, paperPrefixedModel, tailSupports, mem_filter, mem_univ, true_and,
      prod_empty, mul_one]
    have h1 : prefixLabel m₀ 1 = 0 := by
      rw [← productCharacter_zero m₀, prefixLabel_productCharacter]
    rw [h1, conductor_zero, Nat.cast_one]
    exact one_le_paperCutoff hN
  have arithmetic := paperPrefixedModel_arithmetic m₀ p hp hinj law
  obtain ⟨D, hD, hlift⟩ := model.exists_liftMomentBound _ _ arithmetic
  have hr := model.regular _ _ hprefix hzero hm hrp
  have hC : 0 < 1 + C₀ * Ct := by positivity
  have hmom := (model.toFourierModel p (ResidueSpace m₀)).globalMomentBound_of_mixed hC.le hmixed hlift
  have hsharp : Param.PowerSavingBound params :=
    Param.powerSavingBound_of_closingEstimates params_valid
      hclose (mul_pos hC (pow_pos hD 2))
      (fun L hL A _ => (model.toFourierModel p (ResidueSpace m₀)).density_pow_le_energy hr L hL A)
      hmom e'
  simpa only [saving_eq] using (Param.sarkozyBound_iff params).mp hsharp

/-- The structural assumptions on the component laws, the bounds on the primitive
ledger and the robust estimates at the published parameters imply the paper's
exact saving for square-difference-free sets. -/
theorem paper_powerSavingBound
    (hp : ∀ L j, (p L j).Prime)
    (hinj : ∀ L, Function.Injective (p L))
    (μ₀ : FiniteLaw (Slot → ResidueSpace m₀))
    (μp : ∀ (q : ℕ) [NeZero q], FiniteLaw (Slot → ZMod q))
    (hm₀ : HasUniformMarginals μ₀) (hp₀ : SlotReflectionPositive (signedIntegral μ₀.weight))
    (hmp : ∀ (q : ℕ) [NeZero q], q.Prime → HasUniformMarginals (μp q))
    (hpp : ∀ (q : ℕ) [NeZero q], q.Prime → SlotReflectionPositive (signedIntegral (μp q).weight))
    (hunit : ∃ p₀ : ℕ, ∀ (q : ℕ) [NeZero q], q.Prime → p₀ ≤ q → MixedLpBound (μp q) 36 1)
    {l : PrimitiveLedger} (hl : l.Bounds)
    (e : Param.ClosingEstimates params (prefixedFunctional m₀ p (paperLaw m₀ p μ₀ μp)) 6
      l.L₀ l.J (wrapCost l) l.jointConstant) :
    Target.SarkozyBound Target.epsPaper  :=
  paper_powerSavingBound_at_jointTheta m₀ p hp hinj μ₀ μp hm₀ hp₀ hmp hpp hunit
    ((jointTheta_lt_cap l hl).trans closingCap_lt_one) e

end Sarkozy.RecordInduction
