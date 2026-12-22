module

public import Supplement.SelectedReservedLowCovariance
public import Sarkozy.JointRows.StarOpsBounds

/-! The sharp Weil covariance estimate gives cubic-arm decay at every selected prime. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.JointRows.StarOps
open scoped BigOperators

variable {p : ℕ} [Fact p.Prime]

theorem low_arm_bound (hp : 183618441838592≤p) (ν : I→FiniteLaw (ZMod p)) (ds : ∀ i t,(ν i).weight t≤densityCap/p)
    (covariance : CovarianceBound ν ((6001/1000)*(√(p:ℝ))⁻¹)) (s : J) (h : ZMod p→ℝ)
    (supp : ∀t,t∉cellUnion ν → h t=0) :
    ip (blockLaw ν) (wOp ν s h) (wOp ν s h) ≤
      densityCap*(√(p:ℝ))⁻¹^2*setWeight s^2*ip (FiniteLaw.uniform (ZMod p)) h h := by
  have hs := mem_sets2.mp s.property
  have hp0 : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have sq : (√(p:ℝ))⁻¹^2=(p:ℝ)⁻¹ := by rw [inv_pow,Real.sq_sqrt hp0.le]
  by_cases three : s.val.card=3
  · let r := (√(p:ℝ))⁻¹
    have hi : (183618441838592:ℝ)≤p := by exact_mod_cast hp
    have hsqrt : 13549000≤√(p:ℝ) := (Real.le_sqrt (by norm_num) hp0.le).mpr (by norm_num at hi ⊢;linarith only [hi])
    have hr : 0≤r := by positivity
    have rs : r≤1/13549000 := by dsimp only [r];rw [←one_div];exact one_div_le_one_div_of_le (by norm_num) hsqrt
    have bound := wOp_decay ν s (cellUnion ν) (show 0≤(6001/1000)*r by positivity) (fun i _=>covariance i) h supp
    rw [three,←sq] at bound
    apply bound.trans
    apply mul_le_mul_of_nonneg_right _ (FiniteLaw.expect_nonneg _ (fun a=>mul_self_nonneg (h a)))
    change r^2+((6001/1000)*r)^3≤densityCap*r^2*setWeight s^2
    rw [setWeight,ite_eq_left three]
    norm_num only [w,densityCap,Rat.cast_div,Rat.cast_ofNat] 
    have x := mul_le_mul_of_nonneg_right rs (sq_nonneg r)
    nlinarith only [x,sq_nonneg r]
  · rw [setWeight,ite_eq_right three,one_pow,mul_one,sq]
    exact wOp_norm_le_odd (by omega) ν s (card_pos.mp (by omega)) (fun i _=>ds i) h

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
