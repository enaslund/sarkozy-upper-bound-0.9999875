module

public import Supplement.SelectedFoldLowCells

/-! The moving-root arm estimate allows both matching arms to be scaled by 9/10. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.MatchLow
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.JointRows
  Sarkozy.JointRows.StarOps Sarkozy.JointRows.PaleyGauss
open LayerFold (Flat)
variable {p : ℕ} [Fact p.Prime]

open MatchTail (J ds as bs)
abbrev D := MatchTail.D
noncomputable abbrev scale : ℝ := 9/10
noncomputable abbrev aR (p : ℕ) [Fact p.Prime] (i : Fin 6) (T : Finset (Fin 6)) : ℝ :=
  scale*rowParityCoef (p:=p) D i T
noncomputable abbrev bR (i : Fin 6) (T : Finset (Fin 6)) : ℝ := scale*coefB D i T
set_option maxHeartbeats 0 in
private theorem sums : (∀i,∑j,ds i j≤2) ∧ (∀j,∑i,ds i j≤2) ∧
    (∀i,∑k,∑T∈J,as i T*as k T≤2) ∧ (∀i,∑k,∑T∈J,bs i T*bs k T≤2) := by decide +kernel

theorem scalar (h3 : p%4=3) (u v : Fin 6→ZMod p→ℝ) (U V : Finset (Fin 6)→ZMod p→ℝ) :
    |mForm D J (aR p) J bR u U v V| ≤ (262/100)*
      Real.sqrt (vectorNrm univ u^2+vectorNrm J U^2)*Real.sqrt (vectorNrm univ v^2+vectorNrm J V^2) := by
  have dd (i j : Fin 6) : |D i j|=(ds i j:ℝ) := by simp only [ds,D,Int.cast_abs]
  have aa (i : Fin 6) (T : Finset (Fin 6)) : |rowParityCoef (p:=p) D i T|=(as i T:ℝ) := by
    simp only [as,D,rowParityCoef,abs_mul,abs_pow,PaleyGauss.chiR,chi_neg_one h3,Int.cast_neg,Int.cast_one,
      abs_neg,abs_one,one_pow,one_mul,Int.cast_abs,Int.cast_prod]
  have bb (i : Fin 6) (T : Finset (Fin 6)) : |coefB D i T|=(bs i T:ℝ) := by
    simp only [bs,D,coefB,Int.cast_abs,Int.cast_prod]
  have op : Influence.OpBound univ univ (fun i j=>|D i j|) 2 := by
    have H := Influence.opBound_schur (R:=univ) (C:=univ) (A:=fun i j=>|D i j|) (fun _ _=>abs_nonneg _)
      (by norm_num : (0:ℝ)≤2) (by norm_num : (0:ℝ)≤2)
      (fun i _=>by simp only [dd];exact_mod_cast sums.1 i) (fun j _=>by simp only [dd];exact_mod_cast sums.2.1 j)
    rwa [show √((2:ℝ)*2)=2 by norm_num] at H
  have A0 (i k : Fin 6) (T : Finset (Fin 6)) :
      |aR p i T| * |aR p k T|=scale^2*((as i T:ℝ)*(as k T:ℝ)) := by
    simp only [aR,abs_mul,aa,abs_of_nonneg (by norm_num [scale] : 0≤scale)];ring
  have B0 (i k : Fin 6) (T : Finset (Fin 6)) :
      |bR i T| * |bR k T|=scale^2*((bs i T:ℝ)*(bs k T:ℝ)) := by
    simp only [bR,abs_mul,bb,abs_of_nonneg (by norm_num [scale] : 0≤scale)];ring
  have As (i : Fin 6) : ∑k,∑T∈J,|aR p i T| * |aR p k T| ≤81/50 := by
    simp only [A0,←mul_sum]
    have h : ∑k,∑T∈J,(as i T:ℝ)*(as k T:ℝ)≤2 := by exact_mod_cast sums.2.2.1 i
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg scale)).trans_eq (by norm_num [scale])
  have Bs (i : Fin 6) : ∑k,∑T∈J,|bR i T| * |bR k T| ≤81/50 := by
    simp only [B0,←mul_sum]
    have h : ∑k,∑T∈J,(bs i T:ℝ)*(bs k T:ℝ)≤2 := by exact_mod_cast sums.2.2.2 i
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg scale)).trans_eq (by norm_num [scale])
  have H := mForm_bound_odd (by omega : p≠2) D J (aR p) J bR
    (by norm_num : (0:ℝ)≤2) (by norm_num : (0:ℝ)≤81/50) op As Bs u U v V
  apply H.trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  unfold Star.eStar
  rw [Real.sq_sqrt (by norm_num)]
  have z : √((2:ℝ)^2+4*(81/50))≤324/100 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  linarith only [z]

end Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.MatchLow
