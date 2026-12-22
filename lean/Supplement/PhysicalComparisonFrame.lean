module

public import Supplement.PhysicalComparisonNorms
public import Supplement.PhysicalComparisonPolynomial

/-! Retain the full reciprocal middle mass on every symmetric and skew
comparison record, including the merges and the two constants. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
open Finset Sarkozy.PartV Sarkozy.PartVRecords Sarkozy.MiddleRecords Sarkozy.MiddleComparison
  Sarkozy.TheoremC Sarkozy.RecordExpansion

private theorem sum_two_bounds {T : Type} [Fintype T] (hT : Fintype.card T = 2)
    (f : T → ℝ) {K : ℝ} (h : ∀ t, 2*f t ≤ K) : ∑ t, f t ≤ K := by
  calc _ ≤ ∑ _ : T, K/2 := sum_le_sum fun t _ => by linarith [h t]
       _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul,hT,Nat.cast_ofNat]; ring

theorem component_frame_price {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    {acc : X → X → Prop} {E : Type} {Q : Queries E} (D : FrameData X)
    (R : Replacements D acc Q) (hF : FrameFacts D acc Q) {b sel : ℝ} (i : Fin 33)
    (hb : (pieceStart i:ℝ) ≤ b) (hr : D.r = 1 / Real.sqrt b) (hs : 0 ≤ sel)
    (hfh : 0 ≤ D.I.f₁+D.I.h₁) (hFolds : FoldSizes R.N D.r (prices i))
    (hn : NonfoldSizes R.N b D.r (comparisonSymE i) (prices i).aE) :
    (R.toAtom hF).sprice sel ≤ componentPolynomial .sym D.W D.I i D.r * (D.P⁻¹*sel) ∧
      (R.toAtom hF).aprice sel ≤ componentPolynomial .skew D.W D.I i D.r * (D.P⁻¹*sel) := by
  have hX : 4 ≤ pieceStart i := (by decide : 4 ≤ PartV.Q3).trans (pieceStart_ge_Q3 i)
  have hXr : (1:ℝ) < pieceStart i := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 4) hX)
  obtain ⟨hFs,hFa⟩ := hFolds
  obtain ⟨hEs,hEa,hM,hCs,hCa⟩ := hn
  have hsCa (k) := accepting_c2_prices (D.W.w_nonneg .C) D.r_nonneg (by norm_num : (0:ℝ) ≤ 1)
    hXr hb (hCs k) (hCa k)
  simp only [mul_one] at hsCa
  have hC : Fintype.card (PType.Pat .C) = 2 := by rw [PType.card_pat]; rfl
  have cs := sum_two_bounds hC _ (fun k => (hsCa k).1)
  have ca := sum_two_bounds hC _ (fun k => (hsCa k).2)
  rw [hr] at hFs hFa cs ca
  have H := middle_comparison_prices D.W D.I hX hb (le_rfl : (1:ℝ) ≤ 1) (zero_le_one : (0:ℝ) ≤ 1) hfh
    (fun j => R.N (.inl j) .sym) (fun j => R.N (.inl j) .skew)
    (fun j => R.N_nonneg _ _) (fun j => R.N_nonneg _ _) hFs hFa
    (fun j => R.N (.inr (.inl j)) .sym) (fun j => R.N (.inr (.inl j)) .skew)
    (fun j => R.N_nonneg _ _) (fun j => R.N_nonneg _ _) hEs hEa
    (fun j => R.N (.inr (.inr (.inl j))) .sym) (fun j => R.N (.inr (.inr (.inl j))) .skew) hM
    (by simpa only [mul_one] using cs) (by simpa only [mul_one] using ca)
  simp only [← hr, div_one, mul_one] at H
  have hpos : 0 ≤ D.P⁻¹ * sel := mul_nonneg (inv_nonneg.mpr
    (zero_le_one.trans (one_le_midPoly D.W D.r_nonneg))) hs
  have shift {T : Type} [Fintype T] (c : ℝ) (f : T → ℝ) :
      ∑ t, c/D.P*f t*sel = (∑ t, c*f t)*(D.P⁻¹*sel) := by
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  have shiftC (e : ChangeType) :
      ∑ t, D.P⁻¹*(D.W.w .C*D.r^3)*R.N (.inr (.inr (.inr t))) e*sel =
        (∑ t, D.W.w .C*D.r^3*R.N (.inr (.inr (.inr t))) e)*(D.P⁻¹*sel) := by
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [R.sprice_eq hF hfh, R.aprice_eq hF]
  simp only [shift, shiftC]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right H.1 hpos)
    apply le_of_eq
    ring
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right H.2 hpos)
    apply le_of_eq
    ring

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
