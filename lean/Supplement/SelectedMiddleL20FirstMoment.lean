module

public import Supplement.SelectedMiddleStarMean.CoreLaw
public import Supplement.SelectedMiddleStarMean.Assembly
public import Supplement.SelectedMiddleChamberSchur

/-! The signed cubic and quartic stars give the exact first moment of the actual
admissible core marginal. Ahlgren–Ono gives the manuscript's corresponding
absolute bound, which controls both the rectangle and the protected compression. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features.Schur
open Finset Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.Recentering
open Sarkozy.Variance Sarkozy.Variance.WeightedMoment
open Sarkozy.Variance.WeightedIdentityCertificate
open Sarkozy.Variance.WeightedIdentityCertificate.FirstMoment
open Sarkozy.PositiveRoots.CoherentFrame

variable {p : ℕ} [Fact p.Prime] [Nonempty (CoreT (ZMod p))]

noncomputable def starMeanPrice (p : ℕ) : ℝ :=
  let q := (p:ℝ)⁻¹
  let r := (Real.sqrt p)⁻¹
  ((1-q)*(q^2+2*q*r)+8*q^2+33*q^3+25*q^4)/RootMarginal.Z4 q

omit [Fact p.Prime] [Nonempty (CoreT (ZMod p))] in
theorem Z4_pos (h7 : 7<p) : 0 < RootMarginal.Z4 ((p:ℝ)⁻¹) := by
  have hp : (7:ℝ)<p := by exact_mod_cast h7
  have hq : (p:ℝ)⁻¹ < 7⁻¹ := (inv_lt_inv₀ (by positivity) (by norm_num)).mpr hp
  unfold RootMarginal.Z4
  exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

theorem core_softW_first_moment (h3 : p % 4 = 3) (h7 : 7 < p) :
    coreLaw.expect (fun C : CoreT (ZMod p) =>
      (RootMarginal.softW (C.val 0) (C.val 1) (C.val 2) (C.val 3) : ℝ)/p) =
      (mG5 p+8*(p:ℝ)⁻¹^2-33*(p:ℝ)⁻¹^3+25*(p:ℝ)⁻¹^4)/RootMarginal.Z4 ((p:ℝ)⁻¹) := by
  apply (eq_div_iff (Z4_pos h7).ne').mpr
  rw [mul_comm, ← one_div, ← weightedFirst_core h3, weightedFirst_sum,
    first_sum (ZMod p) (by rw [ZMod.ringChar_zmod_n]; omega) (JointRows.PaleyGauss.chi_neg_one h3),g5_eq]
  simp only [q,ZMod.card,one_div]

theorem softW_mean_bound (h3 : p % 4 = 3) (h7 : 7 < p) (ao : Target.AhlgrenOno) :
    |coreLaw.expect (fun C : CoreT (ZMod p) =>
      (RootMarginal.softW (C.val 0) (C.val 1) (C.val 2) (C.val 3) : ℝ)/p)| ≤ starMeanPrice p := by
  let q := (p:ℝ)⁻¹
  let r := (Real.sqrt p)⁻¹
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := prime_q_lt_one
  have hr : r*Real.sqrt p=1 := by apply inv_mul_cancel₀; positivity
  have B := weightedMoment_mG5_bounds p ao (by omega) (q:=q) (by rw [one_div]) hr
  rw [core_softW_first_moment h3 h7, abs_div, abs_of_pos (Z4_pos h7)]
  apply div_le_div_of_nonneg_right _ (Z4_pos h7).le
  change |mG5 p+8*q^2-33*q^3+25*q^4| ≤ (1-q)*(q^2+2*q*r)+8*q^2+33*q^3+25*q^4
  apply abs_le.mpr
  constructor
  · nlinarith only [B.1, sq_nonneg q, pow_nonneg hq 4]
  · nlinarith only [B.2, mul_nonneg (sub_nonneg.mpr hq1.le) (sq_nonneg q),pow_nonneg hq 3]

theorem Kbar_mean_bound (h3 : p % 4 = 3) (h7 : 7 < p) (ao : Target.AhlgrenOno) :
    |coreLaw.expect (fun C : CoreT (ZMod p) => Kbar C.val-1)-2*(p:ℝ)⁻¹| ≤ starMeanPrice p := by
  rw [funext (Kbar_softW (by omega : p≠2)), FiniteLaw.expect_add, FiniteLaw.expect_const,div_eq_mul_inv,add_sub_cancel_left]
  exact softW_mean_bound h3 h7 ao

theorem meanPlus_le (h3 : p % 4 = 3) (h7 : 7 < p) (ao : Target.AhlgrenOno) :
    meanPlus p ≤ 2*(p:ℝ)⁻¹+starMeanPrice p := by
  have hb := Kbar_mean_bound h3 h7 ao
  have hs := (abs_nonneg _).trans hb
  unfold meanPlus
  exact max_le (by positivity) (by linarith only [(abs_le.mp hb).2])

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features.Schur
