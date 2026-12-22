module

public import Supplement.SelectedUpperRootHistoricalMidpointCosts
import all Sarkozy.UpperCapsPaper.HistoricalGraphPrices

/-! The removable row density at each high midpoint and the resulting
physical norms of the real and complex, signed nonstar operators. -/
@[expose] public section
namespace Sarkozy.HistoricalHigh.Midpoint
open Finset Extraction ExtractionK Labellings UpperCapsPaper SpectralD F3Kernel
open Supplement.AnchorPrice HistoricalForest

abbrev sqrtFloor (b : Stage) := Nat.sqrt (floor b)

def divisor (c : Cut) (b : Stage) : ℚ :=
  let s := (sqrtFloor b:ℚ)+1
  match c with
  | .ll20 => ((1+1284/s)^12*(1+7172/s)^24)^2
  | .ll22 => ((1+7172/s)^36)^2

theorem divisor_pos (c : Cut) (b : Stage) : 0 < (divisor c b:ℝ) := by
  cases c <;> unfold divisor <;> push_cast <;> positivity

private theorem sqrt_bound (b : Stage) : Real.sqrt (floor b) ≤ (sqrtFloor b:ℝ)+1 := by
  apply (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
  exact_mod_cast (Nat.sqrt_lt'.mp (Nat.lt_succ_self (Nat.sqrt (floor b)))).le

private theorem rho (b : Stage) (t A : ℕ)
    (hA : (t=8 ∧ A=642) ∨ (t=10 ∧ A=3586))
    (hd : grGraded (floor b) t 36 < 1) :
    1+2*(A:ℝ)/((sqrtFloor b:ℝ)+1) ≤
      (1+grGraded (floor b) t 36)/(1-grGraded (floor b) t 36) := by
  have hs : 0<(floor b:ℝ) := by exact_mod_cast (show 0<floor b by cases b <;> decide +kernel)
  have hge := graded_8_10 hs
  have hr := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hs) (sqrt_bound b)
  have hx : (A:ℝ)/((sqrtFloor b:ℝ)+1) ≤ grGraded (floor b) t 36 := by
    calc _ ≤ (A:ℝ)*(1/Real.sqrt (floor b)) := by simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg A)
         _ ≤ _ := by rcases hA with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [show grGraded (floor b) _ 36=_ from (by first | exact hge.1 | exact hge.2)] <;> norm_num <;> positivity
  apply (le_div_iff₀ (sub_pos.mpr hd)).mpr
  have hnn : 0≤(A:ℝ)/((sqrtFloor b:ℝ)+1) := by positivity
  rw [mul_div_assoc]
  nlinarith only [hx,mul_nonneg hnn (hnn.trans hx)]

theorem divisor_le (c : Cut) (b : Stage) : (divisor c b:ℝ) ≤ grRowsR c.graph (grGraded (floor b)) 36 univ^2 := by
  have hq0 : 0<(floor b:ℝ) := by exact_mod_cast (show 0<floor b by cases b <;> decide +kernel)
  have hq : (anchor 0:ℝ)≤(floor b:ℝ) := by exact_mod_cast (show anchor 0≤floor b by cases b <;> decide +kernel)
  have he := (gpEhat_anti c.graph 36 (anchor_pos 0) hq).trans_lt (ehat c 0)
  have per (t : ℕ) (ht : t≤10) : grGraded (floor b) t 36 < 1 := by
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
    change _ ≤ (∏ i : Fin 36,((1+grGraded (floor b) (rowsDeg0 GraphData.graph20 i) 36)/(1-grGraded (floor b) (rowsDeg0 GraphData.graph20 i) 36)))^2
    rw [rows_product20 (fun t => (1+grGraded (floor b) t 36)/(1-grGraded (floor b) t 36))]
    push_cast
    gcongr
  | ll22 =>
    unfold divisor grRowsR
    change _ ≤ (∏ i : Fin 36,((1+grGraded (floor b) (rowsDeg0 GraphData.graph22 i) 36)/(1-grGraded (floor b) (rowsDeg0 GraphData.graph22 i) 36)))^2
    simp only [all_degree22,prod_const,card_univ,Fintype.card_fin]
    push_cast
    gcongr

def unit {K : Type*} [Semiring K] (c : Cut) (b : Stage) (r : K) : K :=
  (val c b 2:K)*r+(val c b 3:K)*r^2+(val c b 4:K)*r^3

theorem norms {c : Cut} {mid : ℕ} {low : HistoricalAssembly.Table} {high : HighTable}
    (gap : Span c (headEnd c) mid (gapMass c) low high) (ordered : mid ≤ HistoricalFull.FourColumns.startKey)
    (pl : ∀ j i b,low j i b≤lowRoom c j i b) (ph : ∀ j i b,high j i b≤highRoom c j i b)
    (b : Stage) {p : ℕ} [Fact p.Prime] (hp : floor b≤p) (hw : WeilBound (ZMod p)) (hf : FourCycleBound p)
    (hne : (injLabellings (ZMod p) (physical c).G).Nonempty) :
    let D := physical c
    let r := (Real.sqrt (p:ℝ))⁻¹
    let B := (unit c b r/(divisor c b:ℝ))*r
    ‖LinearMap.toContinuousLinearMap (Cx.nsOp D hne)‖ ≤ B ∧
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC (D.halfLaw hne).weight (Cx.nsKer (p:=p) D))‖ ≤ B := by
  intro D r B
  obtain ⟨cs,h,full,low,high⟩ := joint gap ordered pl ph
  have hQ : (0:ℝ)<floor b := by exact_mod_cast (show 0<floor b by cases b <;> decide +kernel)
  have h52 : anchor 0≤floor b := by cases b <;> decide +kernel
  have he := (gpEhat_anti c.graph 36 (anchor_pos 0) (show (anchor 0:ℝ)≤(floor b:ℝ) by exact_mod_cast h52)).trans_lt (ehat c 0)
  have hh := operator c h full hQ he (fun k => (val c b k:ℝ)) (fun k => Nat.cast_nonneg _)
    (priced b h full low high) (ne_of_gt ((show 2<anchor 0 by decide).trans_le (h52.trans hp))) hw hf (by exact_mod_cast hp) hne
  let poly := ∑ k ∈ ({2,3,4}:Finset ℕ),(val c b k:ℝ)*r^k
  have hr : 0≤r := by dsimp [r]; positivity
  have hpoly : 0≤poly := sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr _)
  have hp' : poly = unit c b r * r := by
    unfold poly unit
    norm_num only [sum_insert,show (2:ℕ) ∉ ({3,4}:Finset ℕ) by decide,show (3:ℕ) ∉ ({4}:Finset ℕ) by decide,sum_singleton]
    ring
  have hle := div_le_div_of_nonneg_left hpoly (divisor_pos c b) (divisor_le c b)
  have heq : poly/(divisor c b:ℝ)=B := by rw [hp']; dsimp [B]; ring
  exact ⟨hh.1.trans (hle.trans_eq heq),hh.2.trans (hle.trans_eq heq)⟩

end Sarkozy.HistoricalHigh.Midpoint
