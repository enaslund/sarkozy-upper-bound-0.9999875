module

public import Supplement.SelectedUpperRowPathNormalization
public import Supplement.SelectedUpperRowPathFirstMoments

/-! Compare the common reference norm with the true conditional
matching marginal, retaining the actual normalizing mass. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.Path
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.Labellings
variable {p : ℕ} [Fact p.Prime]
variable (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p) (hb : Function.Injective b)
    (PE : FiniteLaw (Y p×Y p)) (hPE : FlatOn PE (Admissible b))
local notation "μ" => ref hp h3 W b
local notation "K" => Coll.rawKer (F:=ZMod p) (sign false)

include hb hPE in
theorem matching_expect (f : Y p→ℝ) :
    (Thin.left PE).expect f=(μ).expect (fun x=>f x*RowsA.dens1 μ K x) := by
  have h := normalized_form false hp h3 W b hb PE hPE f (fun _=>1)
  rw [Thin.left_expect]
  simp only [mul_one] at h
  rw [←h,kf_one_right]
  unfold ip
  apply FiniteLaw.expect_congr
  intro x
  simp only [kone,RowsA.dens1,←mul_div_assoc,←sum_div]

include hb in
theorem marginal_floor (x : Y p) (hx : (μ).weight x≠0) : 1 ≤ (100001/100000:ℝ)^2*RowsA.dens1 μ K x := by
  have supp : x∈support b := by by_contra h;exact hx (ite_eq_right h)
  have h := (abs_le.mp (raw_row hp h3 W b x hb supp false false)).1
  change -(50*(√(p:ℝ))⁻¹) ≤ kone μ K x-1 at h
  have m := abs_le.mp (first_moments hp h3 W b hb false).1
  have r := RowFoldE.inv_sqrt_le hp
  have m0 : 0<RowsA.mass μ K := by linarith [m.1]
  unfold RowsA.dens1
  rw [←mul_div_assoc,le_div_iff₀ m0]
  norm_num
  linarith only [h,m.2,r]

include hb hPE in
theorem ref_norm_le_match (f : Y p→ℝ) :
    nrm μ f ≤ (100001/100000:ℝ)*nrm (Thin.left PE) f := by
  have e := matching_expect hp h3 W b hb PE hPE (fun x=>f x*f x)
  have hsq : ip μ f f ≤ (100001/100000:ℝ)^2*ip (Thin.left PE) f f := by
    unfold ip
    rw [e,←FiniteLaw.expect_const_mul]
    unfold FiniteLaw.expect
    refine sum_le_sum fun x _=>?_
    by_cases hx : (μ).weight x=0
    · simp only [hx,zero_mul,le_refl]
    apply mul_le_mul_of_nonneg_left _ ((μ).nonneg _)
    have q := mul_le_mul_of_nonneg_right (marginal_floor hp h3 W b hb x hx) (sq_nonneg (f x))
    nlinarith only [q]
  rw [←sq_le_sq₀ (Blocks.nrm_nonneg _ _) (mul_nonneg (by norm_num) (Blocks.nrm_nonneg _ _)),mul_pow]
  have pos (ν : FiniteLaw (Y p)) : 0 ≤ ip ν f f := sum_nonneg (fun x _=>mul_nonneg (ν.nonneg x) (mul_self_nonneg _))
  simpa only [nrm,Real.sq_sqrt (pos _)] using hsq

end Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.Path
