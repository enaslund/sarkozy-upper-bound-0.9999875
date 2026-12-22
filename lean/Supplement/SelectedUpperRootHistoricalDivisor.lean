module

public import Supplement.SelectedUpperRootHistoricalSharpNonstar
import all Supplement.SelectedUpperRootHistoricalInterpolation
import all Supplement.SelectedUpperRootHistoricalBandData
import all Sarkozy.UpperCapsPaper.HistoricalGraphPrices

/-! A rational lower bound on the removable full-row factor on each of the
301 starts. The two factors use the exact internal degree multiplicities. -/
@[expose] public section
namespace Sarkozy.HistoricalHigh.LowInterpolation.Sharp

open Finset Extraction ExtractionK Labellings UpperCapsPaper SpectralD F3Kernel
open Supplement.AnchorPrice HistoricalForest Band
abbrev sqrtFloor (b : Fin 301) := Nat.sqrt (start b)

def divisor (c : Cut) (b : Fin 301) : ℚ :=
  let s := (sqrtFloor b:ℚ)+1
  match c with
  | .ll20 => ((1+1284/s)^12*(1+7172/s)^24)^2
  | .ll22 => ((1+7172/s)^36)^2

theorem divisor_pos (c : Cut) (b : Fin 301) : 0 < (divisor c b:ℝ) := by
  cases c <;> unfold divisor <;> push_cast <;> positivity

private theorem sqrt_bound (b : Fin 301) : Real.sqrt (start b) ≤ (sqrtFloor b:ℝ)+1 := by
  apply (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
  exact_mod_cast (Nat.sqrt_lt'.mp (Nat.lt_succ_self (Nat.sqrt (start b)))).le

private theorem rho (b : Fin 301) (t A : ℕ)
    (hA : (t=8 ∧ A=642) ∨ (t=10 ∧ A=3586))
    (hd : grGraded (start b) t 36 < 1) :
    1+2*(A:ℝ)/((sqrtFloor b:ℝ)+1) ≤
      (1+grGraded (start b) t 36)/(1-grGraded (start b) t 36) := by
  have hs : 0<(start b:ℝ) := by
    exact_mod_cast ((by decide +kernel : ∀ k : Fin 301, 0 < start k) b)
  have hge := graded_8_10 hs
  have hr := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hs) (sqrt_bound b)
  have hx : (A:ℝ)/((sqrtFloor b:ℝ)+1) ≤ grGraded (start b) t 36 := by
    calc _ ≤ (A:ℝ)*(1/Real.sqrt (start b)) := by simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg A)
         _ ≤ _ := by rcases hA with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [show grGraded (start b) _ 36=_ from (by first | exact hge.1 | exact hge.2)] <;> norm_num <;> positivity
  apply (le_div_iff₀ (sub_pos.mpr hd)).mpr
  have hnn : 0≤(A:ℝ)/((sqrtFloor b:ℝ)+1) := by positivity
  rw [mul_div_assoc]
  nlinarith only [hx,mul_nonneg hnn (hnn.trans hx)]

theorem divisor_le (c : Cut) (b : Fin 301) : (divisor c b:ℝ) ≤ grRowsR c.graph (grGraded (start b)) 36 univ^2 := by
  have hb := (band_located b).2.1
  have hq : point (left b) ≤ start b := by rw [point_eq]; exact_mod_cast hb
  have hq0 := (point_pos (left b)).trans_le hq
  have he := (gpEhat_anti c.graph 36 (point_pos _) hq).trans_lt (anchor_ehat c (left b))
  have per (t : ℕ) (ht : t≤10) : grGraded (start b) t 36 < 1 := by
    apply lt_of_le_of_lt _ he
    unfold gpEhat
    apply (grErr_graded hq0 36).mono _ (by positivity) _ _
    cases c with
    | ll20 => exact ht.trans_eq max_degree20.symm
    | ll22 =>
      exact ht.trans ((all_degree22 (0:Fin 36)).ge.trans (le_sup (f:=rowsDeg0 GraphData.graph22) (mem_univ 0)))
  have h8 := rho b 8 642 (Or.inl ⟨rfl,rfl⟩) (per 8 (by decide))
  have h10 := rho b 10 3586 (Or.inr ⟨rfl,rfl⟩) (per 10 le_rfl)
  norm_num only [Nat.cast_ofNat,show 2*(642:ℝ)=1284 by norm_num,show 2*(3586:ℝ)=7172 by norm_num] at h8 h10
  cases c with
  | ll20 =>
    unfold divisor grRowsR
    change _ ≤ (∏ i : Fin 36,((1+grGraded (start b) (rowsDeg0 GraphData.graph20 i) 36)/(1-grGraded (start b) (rowsDeg0 GraphData.graph20 i) 36)))^2
    rw [rows_product20 (fun t => (1+grGraded (start b) t 36)/(1-grGraded (start b) t 36))]
    push_cast
    gcongr
  | ll22 =>
    unfold divisor grRowsR
    change _ ≤ (∏ i : Fin 36,((1+grGraded (start b) (rowsDeg0 GraphData.graph22 i) 36)/(1-grGraded (start b) (rowsDeg0 GraphData.graph22 i) 36)))^2
    simp only [all_degree22,prod_const,card_univ,Fintype.card_fin]
    push_cast
    gcongr

end Sarkozy.HistoricalHigh.LowInterpolation.Sharp
