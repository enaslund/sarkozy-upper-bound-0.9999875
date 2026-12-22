module

public import Supplement.SelectedUpperFEFrame
public import Sarkozy.SpectralD.StarMatrixFeatures
public import Sarkozy.MiddleRecords.CollisionMatrix
public import Sarkozy.SecondOrder.StarBudgets

/-! The fifteen-dimensional FE22 star coefficient matrix. A weighted Schur
test with a separate weight on the six pair features gives a bound within
two millionths of the limiting spectral radius (1+√2). -/
@[expose] public section

namespace Sarkozy.RecordInduction.UpperPrime.FE.Frame

open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralD.StarMatrix
open scoped BigOperators ComplexConjugate

variable (p : ℕ) [Fact p.Prime]

noncomputable def sign (i j : Site) : ℝ := chiRe (Spectral.sgnF (p:=p) D i j)

noncomputable def left (i : Site) (S : Finset Site) : ℝ :=
  if S = nb i then ∏ j ∈ S, sign p i j else 0

noncomputable def right (S : Finset Site) (j : Site) : ℝ :=
  if S = nb j then ∏ i ∈ S, sign p i j else 0

noncomputable def major : Index → Index → ℕ
  | .inl i, .inl j => if i ∈ nb j then 1 else 0
  | .inl i, .inr S => if S.val = nb i then 1 else 0
  | .inr S, .inl j => if S.val = nb j then 1 else 0
  | .inr _, .inr _ => 0

def weight : Index → ℕ
  | .inl _ => 1000000
  | .inr _ => 414214

theorem major_symmetric : ∀ a b : Index, major a b = major b a := by decide +kernel

theorem weighted_rows : ∀ a : Index,
    1000000 * ∑ b, major a b * weight b ≤ 2414215 * weight a := by decide +kernel

theorem sign_abs (i j : Site) : |sign p i j| ≤ 1 := Spectral.abs_quadraticChar_le_one _

theorem sign_zero {i j : Site} (h : i ∉ nb j) : sign p i j = 0 := by
  have h0 : D.sgn i j = 0 := by
    have hn : i ∉ D.Nset j := (neighbors ▸ h)
    simpa only [Cuts.SpecData.Nset,mem_filter,mem_univ,true_and,not_not] using hn
  simp [sign,chiRe,Spectral.sgnF,h0]

theorem entries (a b : Index) :
    ‖matI (starM0 (left p) (right p) pairs) (starM1 (sign p) pairs) a b‖ ≤ (major a b:ℝ) := by
  rcases a with i | S <;> rcases b with j | T
  · simp only [matI,starM0,starM1,Complex.ofReal_zero,zero_add,norm_mul,Complex.norm_I,
      one_mul,Complex.norm_real,Real.norm_eq_abs,major]
    split_ifs with h
    · exact (sign_abs p i j).trans_eq (by norm_num)
    · simp [sign_zero p h]
  · simp only [matI,starM0,starM1,Complex.ofReal_zero,mul_zero,add_zero,Complex.norm_real,
      Real.norm_eq_abs,pair_size T]
    by_cases h : T.val=nb i
    · simp only [left,h,↓reduceIte,major,Nat.cast_one,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_prod]
      exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun b _ => sign_abs p i b)
    · simp [left,h,major]
  · simp only [matI,starM0,starM1,Complex.ofReal_zero,mul_zero,add_zero,Complex.norm_real,Real.norm_eq_abs]
    by_cases h : S.val=nb j
    · simp only [right,h,↓reduceIte,major,Nat.cast_one,abs_prod]
      exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => sign_abs p i j)
    · simp [right,h,major]
  · simp [matI,starM0,starM1,major]

theorem matrix_norm :
    NormLe (matI (starM0 (left p) (right p) pairs) (starM1 (sign p) pairs)) (2414215/1000000) := by
  let M := matI (starM0 (left p) (right p) pairs) (starM1 (sign p) pairs)
  let B := fun a b : Index => (major a b:ℝ)
  have hw (a : Index) : 0 < (weight a:ℝ) := by cases a <;> norm_num [weight]
  have hrow (a : Index) : ∑ b, B a b * (weight b:ℝ) ≤ (2414215/1000000)*(weight a:ℝ) := by
    have hn : (1000000:ℝ) * ∑ b, (major a b:ℝ)*(weight b:ℝ) ≤ 2414215*(weight a:ℝ) := by
      exact_mod_cast weighted_rows a
    dsimp only [B]
    linarith
  intro w z
  have h := MiddleRecords.schur_weighted_form B (fun a => (weight a:ℝ))
    (fun _ _ => Nat.cast_nonneg _) (fun a b => by simp only [B,major_symmetric a b])
    hw (by norm_num : 0 ≤ (2414215/1000000:ℝ)) hrow (fun a => ‖z a‖) (fun a => ‖w a‖)
  have hb : ‖bform M w z‖ ≤ ∑ a, ‖w a‖ * ∑ b, B a b * ‖z b‖ := by
    unfold bform
    apply (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
    rw [mul_sum]
    apply (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
    rw [norm_mul,norm_mul,Complex.norm_conj,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (entries p a b) (norm_nonneg _)) (norm_nonneg _)
  exact hb.trans ((le_abs_self _).trans (h.trans_eq (by unfold vnorm; ring)))

end Sarkozy.RecordInduction.UpperPrime.FE.Frame
