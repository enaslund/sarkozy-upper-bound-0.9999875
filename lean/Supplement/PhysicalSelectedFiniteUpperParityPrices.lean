module

public import Supplement.UpperParityWeights
public import Supplement.PhysicalSelectedFiniteUpperPairing
public import Supplement.BandPrimeCounts

/-! The two finite-upper price factors of §24a, restricted to the actual
upper atoms. The comparison and the mean may use the same assigned prices
after their coefficient difference has been proved nonnegative. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
open Finset Sarkozy.RecordExpansion Choice Sarkozy.TheoremC Sarkozy.PartV Sarkozy.PartVLaws
  Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainTarget Sarkozy.MainAnchor
  Sarkozy.RecordInduction.Production Sarkozy.RecordInduction.BlockClosing

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "D" => productionData H
set_option synthInstance.maxSize 1024
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

/-- Exact costs of the nonempty physical upper words of each parity. -/
noncomputable def evenCost (L : ℕ) : ℝ := ∑ ω ∈ (words H L).filter (fun ω => Even (skewCount ω)),monomial ((D).CL.π L) ω
noncomputable def oddCost (L : ℕ) : ℝ := ∑ ω ∈ (words H L).filter (fun ω => Odd (skewCount ω)),monomial ((D).CL.π L) ω

/-- Both caps use exactly the finite upper coordinates, excluding the clique
and tail padding. The arithmetic progression bound prices their 310 bands. -/
theorem parity_prices (bmor : Target.BMOR) (L : ℕ) :
    evenCost H L ≤ Real.exp 0.008718625886*Real.cosh 0.002868387576-1 ∧
    oddCost H L ≤ Real.exp 0.008718625886*Real.sinh 0.002868387576 := by
  let π := (D).CL.π L
  have hn (b t e) : 0 ≤ π b t e := mul_nonneg ((D).CL.πt_nonneg L b t e) ((D).selectionFactor_nonneg L b)
  have h := UpperParity.bounds π (sites L) hn
  have cap := UpperPrice.direct_prices (UpperPrice.BandPrimeCounts.of_bmor bmor).charges I.toFamily.localPrices
  have sym (b : UpperPrice.UpperBlock) : symTotal π (upperAtom L b) ≤ I.toFamily.symPrice b.2.val :=
    ((atomPrices H (summability H)).upper L b).1
  have skew (b : UpperPrice.UpperBlock) : skewTotal π (upperAtom L b) ≤ I.toFamily.skewPrice b.2.val :=
    ((atomPrices H (summability H)).upper L b).2.1
  have hs : ∑ b ∈ sites L,symTotal π b < 0.008718625886 := by
    rw [sites,sum_map]
    exact (sum_le_sum fun b _ => sym b).trans_lt ((UpperPrice.upperSum_eq _).trans_lt cap.1)
  have ha : ∑ b ∈ sites L,skewTotal π b < 0.002868387576 := by
    rw [sites,sum_map]
    exact (sum_le_sum fun b _ => skew b).trans_lt ((UpperPrice.upperSum_eq _).trans_lt cap.2)
  have hz : 0 ≤ ∑ b ∈ sites L,skewTotal π b := sum_nonneg fun b _ => sum_nonneg fun t _ => hn b t _
  have exp := Real.exp_le_exp.mpr hs.le
  have cosh := Real.cosh_le_cosh.mpr (show |∑ b ∈ sites L,skewTotal π b| ≤ |0.002868387576| by
    rw [abs_of_nonneg hz,abs_of_nonneg (by norm_num)];exact ha.le)
  have sinh := Real.sinh_le_sinh.mpr ha.le
  exact ⟨h.1.trans (sub_le_sub_right (mul_le_mul exp cosh (Real.cosh_pos _).le (Real.exp_pos _).le) 1),
    h.2.trans (mul_le_mul exp sinh (Real.sinh_nonneg_iff.mpr hz) (Real.exp_pos _).le)⟩

/-- Complete a residual at the two upper caps only after combining its
comparison and mean coefficients for each parity. -/
theorem parity_residual (bmor : Target.BMOR) (L : ℕ) {se so me mo : ℝ}
    (he : 0≤63*se-me) (ho : 0≤63*so-mo) :
    63*(se*evenCost H L + so*oddCost H L) - (me*evenCost H L + mo*oddCost H L) ≤
      (63*se-me)*(Real.exp 0.008718625886*Real.cosh 0.002868387576-1) +
      (63*so-mo)*(Real.exp 0.008718625886*Real.sinh 0.002868387576) := by
  obtain ⟨e,o⟩ := parity_prices H bmor L
  exact le_trans (le_of_eq (by ring)) (add_le_add (mul_le_mul_of_nonneg_left e he)
    (mul_le_mul_of_nonneg_left o ho))

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
