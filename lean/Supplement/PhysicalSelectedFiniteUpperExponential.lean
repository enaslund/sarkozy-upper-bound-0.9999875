module

public import Supplement.PhysicalSelectedFiniteUpperBackground
public import Sarkozy.MeanCredit.Sanity

/-! Complete the positive residual series over all fold degrees. The
upper skew parity decides whether the matching background or the
single marked matching position receives the even exponential series. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
open Finset Filter Sarkozy.Allocation Sarkozy.ClassData Sarkozy.MeanCredit Sarkozy.MeanCredit2

set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

noncomputable def parityExp (odd : Bool) (x : ℝ) := if odd then Real.sinh x else Real.cosh x

noncomputable def parityTerm (odd : Bool) (x : ℝ) (k : ℕ) :=
  if Even (odd.toNat+k) then x^k/(k.factorial:ℝ) else 0

private theorem complement (odd : Bool) (k : ℕ) : Even ((!odd).toNat+k) ↔ ¬Even (odd.toNat+k) := by
  cases odd <;> simp only [Bool.not_false,Bool.not_true,Bool.toNat_true,Bool.toNat_false,Nat.zero_add,Nat.even_iff] <;> omega

private theorem parity_sum (odd : Bool) (x : ℝ) : HasSum (parityTerm odd x) (parityExp odd x) := by
  cases odd with
  | false => exact hasSum_even_exp x |>.congr_fun (fun k => by simp [parityTerm])
  | true =>
    have full : HasSum (fun k : ℕ => x^k/(k.factorial:ℝ)) (Real.exp x) := by
      have h := NormedSpace.expSeries_div_hasSum_exp (𝔸:=ℝ) x
      simpa only [Real.exp_eq_exp_ℝ] using h
    have ev := hasSum_even_exp x
    have val : Real.exp x-Real.cosh x=Real.sinh x := by rw [Real.sinh_eq,Real.cosh_eq];ring
    change HasSum _ (Real.sinh x)
    rw [←val]
    apply (full.sub ev).congr_fun
    intro k
    have c := complement false k
    change Even (1+k) ↔ ¬Even (0+k) at c
    simp only [Nat.zero_add] at c
    by_cases h : Even k <;> simp [parityTerm,c,h]

/-- The positive completion at one upper parity. The two subtracted
terms retain respectively the full and the single-marked physical mean. -/
noncomputable def upperParityExponential (odd : Bool) (X V G : ℝ) :=
  63*Real.exp (V+G)*parityExp odd X-upperMeanBackground false V G*parityExp odd ((sigmaQ:ℝ)*X) +
    X*(63*Real.exp (V+G)*parityExp (!odd) X-upperMeanBackground true V G*parityExp (!odd) ((sigmaQ:ℝ)*X))

theorem upperFold_sum (odd : Bool) (X V G : ℝ) :
    HasSum (fun k => upperFoldMonomial odd.toNat k X*upperOutsideValue odd.toNat k V G)
      (upperParityExponential odd X V G) := by
  let base := 63*Real.exp (V+G)
  let y := (sigmaQ:ℝ)*X
  have aligned := ((parity_sum odd X).mul_left base).sub ((parity_sum odd y).mul_left (upperMeanBackground false V G))
  have marked := ((parity_sum (!odd) X).mul_left base).sub ((parity_sum (!odd) y).mul_left (upperMeanBackground true V G))
  apply (aligned.add (marked.mul_left X)).congr_fun
  intro k
  have c := complement odd k
  by_cases h : Even (odd.toNat+k)
  · have other := mt c.mp (not_not.mpr h)
    simp only [upperFoldMonomial,upperMark,upperOutsideValue,parityTerm,h,other,ite_true,ite_false,
      not_true_eq_false,decide_false,pow_zero,one_mul,mul_zero,sub_zero,add_zero,y,mul_pow,base]
    ring
  · have other := c.mpr h
    simp only [upperFoldMonomial,upperMark,upperOutsideValue,parityTerm,h,other,ite_true,ite_false,
      not_false_eq_true,decide_true,pow_one,mul_zero,sub_zero,zero_add,y,mul_pow,base]
    ring

theorem completedUpper_le_exponential (odd : Bool) (S : Finset BlockDegrees) (X V G : ℝ)
    (hx : 0≤X) (hv : 0≤V) (hg : 0≤G) :
    (∑ d∈S,completedUpperTerm odd.toNat X V G d) ≤ upperParityExponential odd X V G := by
  refine (completedUpper_le_folds odd.toNat S X V G hx hv hg).trans ?_
  apply sum_le_hasSum _ _ (upperFold_sum odd X V G)
  intro k _
  exact mul_nonneg (by unfold upperFoldMonomial; positivity) (upperOutside_nonneg _ _ _ _ hv hg)

theorem fixedUpperParityPrice_le_exponential (w : Target.Weil) (odd : Bool) :
    let X := physicalMiddleTotals w
    fixedUpperParityPrice w odd.toNat ≤ upperParityExponential odd X.1 X.2.1 X.2.2 := by
  let X := physicalMiddleTotals w
  obtain ⟨hx,hv,hg⟩ := physicalMiddleTotals_nonneg w
  exact (fixedUpperParityPrice_le_degrees w odd.toNat).trans (completedUpper_le_exponential odd _ X.1 X.2.1 X.2.2 hx hv hg)

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
