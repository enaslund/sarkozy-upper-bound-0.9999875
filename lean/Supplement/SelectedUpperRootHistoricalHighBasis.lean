module

public import Supplement.SelectedUpperRootHistoricalHighData
public import Sarkozy.F3Kernel.AnchorArithmetic

/-! Every occupied cell of the two high nonstar factor tables bounds its
physical integrated or covered vertex price. The anchor square roots are
integers, so the graded error is rational at each of these five points. -/
@[expose] public section
namespace Sarkozy.HistoricalHigh

open Finset Sarkozy.Supplement.AnchorPrice Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.Labellings Sarkozy.F3Kernel

private def err (j : Fin 5) (s m : ℕ) : ℚ :=
  (if s=0 then 0 else ((s:ℚ)-3)*2^(s-1)+2)/(rootSize j) +
  ((if s=0 then 0 else 2^(s-1)-1)+2^s*(m:ℚ))/(anchor j)

private def maxSum : Cut → Bool → ℕ
  | .ll20,false => 810 | .ll20,true => 134112
  | .ll22,false => 1528 | .ll22,true => 1117056

private theorem max_sum (c : Cut) (b : Bool) (s : ℕ) :
    leafS c.graph c.sign (realWeight c b) s ≤ (maxSum c b:ℝ) := by
  cases c <;> cases b
  exacts [GraphData.leafS_m20 s,GraphData.leafS_rho20 s,GraphData.leafS_m22 s,GraphData.leafS_rho22 s]

private def factor (c : Cut) (j : Fin 5) (b : Bool) (s : ℕ) : ℚ :=
  (1+err j s (excluded b)+(2^s*(maxSum c b:ℚ))/(anchor j))/(1-err j 10 36)

set_option maxHeartbeats 3000000 in
private theorem cell (c : Cut) : ∀ (j : Fin 5), err j 10 36 < 1 ∧
    ∀ (b : Bool) (s : Fin 21),factor c j b s ≤ (((row c j).basis.base b s:ℚ)/2^48)^2 := by
  cases c <;> decide +kernel

theorem anchor_pos (j : Fin 5) : 0 < (anchor j:ℝ) := by
  have h := (coordinates .ll20 j).2.1
  exact_mod_cast (show 0 < anchor j by omega)

private theorem err_cast (j : Fin 5) (s m : ℕ) :
    (err j s m:ℝ)=grGraded (anchor j) s m := by
  have hq := anchor_pos j
  have hs : Real.sqrt (anchor j:ℝ)=(rootSize j:ℝ) := by unfold anchor; push_cast; rw [Real.sqrt_sq (by positivity)]
  rw [gp_grGraded_eq hq,hs]
  unfold err gradedA gradedB
  split_ifs <;> push_cast <;> unfold anchor <;> push_cast <;> ring

theorem ehat (c : Cut) (j : Fin 5) : gpEhat c.graph (anchor j) 36 < 1 := by
  have h := (grErr_graded (anchor_pos j) 36).mono 36 (by norm_num) _ _ c.degree
  exact h.trans_lt ((err_cast j 10 36).symm.trans_lt (by exact_mod_cast (cell c j).1))

theorem factor_sqrt (c : Cut) (j : Fin 5) (b : Bool) (s : ℕ) (hs : s≤20) :
    Real.sqrt (physicalFactor c (anchor j) b s) ≤ ((row c j).basis.base b s:ℝ)/2^48 := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have heh : gpEhat c.graph (anchor j) 36 ≤ (err j 10 36:ℝ) := by
    rw [err_cast]
    exact (grErr_graded (anchor_pos j) 36).mono 36 (by norm_num) _ _ c.degree
  have he : (err j 10 36:ℝ) < 1 := by exact_mod_cast (cell c j).1
  have hn : (0:ℝ) ≤ grGraded (anchor j) s (excluded b) := gp_grGraded_nonneg (anchor_pos j) s (by positivity)
  have hc (b : Bool) : physicalFactor c (anchor j) b s =
      (1+grGraded (anchor j) s (excluded b)+2^s*leafS c.graph c.sign (realWeight c b) s/(anchor j))/
      (1-gpEhat c.graph (anchor j) 36) := by
    cases b <;> simp only [physicalFactor,grLeafFm,grLeafFrho,Bool.false_eq_true,ite_false,ite_true,
      excluded,realWeight,Nat.cast_ofNat,inv_pow,Real.sq_sqrt (anchor_pos j).le] <;> ring_nf
  rw [hc]
  have hb := (Rat.cast_le (K:=ℝ)).mpr ((cell c j).2 b ⟨s,by omega⟩)
  push_cast at hb
  apply le_trans _ hb
  unfold factor
  push_cast
  rw [err_cast]
  apply div_le_div₀ (by positivity) _ (by linarith) (by linarith)
  exact add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (max_sum c b s) (by positivity : (0:ℝ) ≤ 2^s)) (anchor_pos j).le) _

end Sarkozy.HistoricalHigh
