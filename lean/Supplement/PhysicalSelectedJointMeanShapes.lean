module

public import Supplement.PhysicalSelectedJointMeanClassGates

/-! The combined mean and comparison coefficients on an individual
orientation of a middle comparison diagonal. The degree-two fold pays
both mean charges before the comparison residual is priced. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Sarkozy.ClassData Sarkozy.Allocation

def OddFoldDegree (k : ℕ) := k=1 ∨ k=3 ∨ k=5
def EvenFoldDegree (k : ℕ) := k=2 ∨ k=4 ∨ k=6

noncomputable def matchingWordSum {J : Type} [Fintype J] [DecidableEq J] (z : J → ℝ) (j : J → Fin 2) :=
  (∑ a,∑ b∈univ.erase a,(matchingWordCostQ (j a==j b):ℝ)*(z a*z b))/2

noncomputable def selectedMeanShape {J : Type} [Fintype J] (z : J → ℝ) (k n : ℕ) (pure : Bool) := open Classical in
  (if k=0 ∧ 2≤n then (etaMeanQ pure n:ℝ)*secondSum z else 0)+
    (if OddFoldDegree k ∧ 1≤n then (sigmaQ^k*zetaMeanQ pure n:ℚ)*firstSum z else 0)+
    (if EvenFoldDegree k then (sigmaQ^k*rhoMeanQ pure n:ℚ) else 0:ℝ)

noncomputable def selectedGrossShape {J : Type} [Fintype J] [DecidableEq J] (z : J → ℝ) (j : J → Fin 2) (k n : ℕ) := open Classical in
  (if k=0 ∧ 2≤n then matchingWordSum z j else 0)+
    (if OddFoldDegree k ∧ 1≤n then (1/4:ℝ)*firstSum z else 0)+
    (if EvenFoldDegree k then (pureFoldCostQ k:ℝ) else 0)

theorem selected_shape_residual {J : Type} [Fintype J] [DecidableEq J] (z : J → ℝ) (hz : ∀ a,0≤z a)
    (j : J → Fin 2) (k n : ℕ) (pure : Bool) :
    (if k=2 then (4/(hStar:ℝ)^2) else 0)+selectedMeanShape z k n pure≤63*selectedGrossShape z j k n := by
  classical
  have hm (h : k=0 ∧ 2≤n) :
      (etaMeanQ pure n:ℝ)*secondSum z≤63*matchingWordSum z j := marked_matching_residual z hz j n h.2 pure
  have ho (h : OddFoldDegree k ∧ 1≤n) :
      ((sigmaQ^k*zetaMeanQ pure n:ℚ):ℝ)*firstSum z≤63*((1/4:ℝ)*firstSum z) := by
    have H := (Rat.cast_le (K:=ℝ)).mpr (actual_odd_word_gate h.1 h.2 pure).2
    push_cast at H
    have e := mul_le_mul_of_nonneg_right H (show 0≤firstSum z from sum_nonneg (fun a _ => hz a))
    push_cast
    linarith only [e]
  have he (h : EvenFoldDegree k) : (if k=2 then (4/(hStar:ℝ)^2) else 0)+((sigmaQ^k*rhoMeanQ pure n:ℚ):ℝ) ≤
      63*(pureFoldCostQ k:ℝ) := by
    have H := (Rat.cast_le (K:=ℝ)).mpr (actual_even_word_gate h n pure).2
    push_cast at H ⊢
    by_cases h₂ : k=2 <;> simp only [h₂,ite_true,ite_false,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_zero] at H ⊢ <;> exact H
  have b₁ : (if k=0 ∧ 2≤n then (etaMeanQ pure n:ℝ)*secondSum z else 0) ≤
      63*(if k=0 ∧ 2≤n then matchingWordSum z j else 0) := by split_ifs with h <;> first | exact hm h | simp
  have b₂ : (if OddFoldDegree k ∧ 1≤n then ((sigmaQ^k*zetaMeanQ pure n:ℚ):ℝ)*firstSum z else 0) ≤
      63*(if OddFoldDegree k ∧ 1≤n then (1/4:ℝ)*firstSum z else 0) := by split_ifs with h <;> first | exact ho h | simp
  have b₃ : (if k=2 then (4/(hStar:ℝ)^2) else 0)+(if EvenFoldDegree k then ((sigmaQ^k*rhoMeanQ pure n:ℚ):ℝ) else 0) ≤
      63*(if EvenFoldDegree k then (pureFoldCostQ k:ℝ) else 0) := by
    by_cases h : EvenFoldDegree k
    · simpa only [ite_eq_left h] using he h
    · have h₂ : k≠2 := fun hh => h (Or.inl hh)
      simp only [ite_eq_right h,ite_eq_right h₂,add_zero,mul_zero,le_rfl]
  unfold selectedMeanShape selectedGrossShape
  linarith only [b₁,b₂,b₃]

end Sarkozy.RecordInduction.Selected.Repair
