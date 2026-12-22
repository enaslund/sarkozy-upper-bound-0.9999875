module

public import Supplement.MiddleRowMatching
public import Sarkozy.Influence.SquareShift
public import Sarkozy.Influence.Bridge

/-! Deleting a middle label from the directed Paley graph restricts its
square-shift matrix to a principal submatrix. The loss in either degree is
at most one. These two facts control the maximal correlation in the actual
outer marginals, including their normalization. -/

@[expose] public section

namespace Sarkozy.RecordInduction.MiddleRow
open Finset Sarkozy.Peyre Sarkozy.Influence Sarkozy.PartV

private theorem shift_one_label (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    OpBound univ univ
      (fun x y : Fin 1 → ZMod p => sqInd (y 0 - x 0) - 1/2) ((√(p : ℝ)+1)/2) := by
  let e := Equiv.funUnique (Fin 1) (ZMod p)
  have sum_one (f : (Fin 1 → ZMod p) → ℝ) : ∑ x, f x = ∑ t, f (e.symm t) :=
    Fintype.sum_equiv e _ _ (fun x => by simp)
  intro f
  have h := squareShiftBound hp 1 (Or.inl rfl) (fun t => f (e.symm t))
  simp only [one_mul] at h
  rw [sum_one, sum_one (fun x => f x ^ 2)]
  simp_rw [sum_one (fun y => _ * f y)]
  exact h

/-- Correlation for a one-layer fold with a forbidden middle label, in terms
of the degrees of the induced Paley graph. -/
theorem restricted_fold_correlation {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    (b : Fin 1 → ZMod p) (μ : FiniteLaw ((Fin 1 → ZMod p) × (Fin 1 → ZMod p)))
    {c : ℝ} (hc : 0 < c)
    (hw : ∀ x y, μ.weight (x,y) = if x ≠ b ∧ y ≠ b ∧
      quadraticChar (ZMod p) (y 0 - x 0) = 1 then c else 0)
    (hrow : ∀ x, x ≠ b → ((p : ℝ)-3)/2 ≤
      (((univ.filter fun y : Fin 1 → ZMod p => quadraticChar (ZMod p) (y 0 - x 0) = 1).erase b).card : ℝ))
    (hcol : ∀ y, y ≠ b → ((p : ℝ)-3)/2 ≤
      (((univ.filter fun x : Fin 1 → ZMod p => quadraticChar (ZMod p) (y 0 - x 0) = 1).erase b).card : ℝ)) :
    maxCorr μ Prod.fst Prod.snd ≤ (√(p : ℝ)+1)/((p : ℝ)-3) := by
  classical
  let S := univ.erase b
  let K (x y : Fin 1 → ZMod p) : ℝ :=
    if x ≠ b ∧ y ≠ b ∧ quadraticChar (ZMod p) (y 0 - x 0) = 1 then 1 else 0
  have hK : ∀ x y, 0 ≤ K x y := by intro x y; dsimp only [K]; split_ifs <;> norm_num
  have hw' (x y) : μ.weight (x,y) = c * K x y := by rw [hw]; simp [K, mul_ite]
  have total : c * (∑ x, ∑ y, K x y) = 1 := by
    simpa only [Fintype.sum_prod_type, hw', ← mul_sum] using μ.total
  have hZ : 0 < ∑ x, ∑ y, K x y := by
    apply pos_of_mul_pos_right (a := c) (by rw [total]; norm_num) hc.le
  have hμ : μ = kernelLaw K hK hZ := by
    apply law_ext
    rintro ⟨x,y⟩
    rw [hw']
    change c * K x y = K x y / _
    exact (eq_div_iff hZ.ne').mpr (by linear_combination K x y * total)
  have hs : ∀ x y, K x y ≠ 0 → x ∈ S ∧ y ∈ S := by
    intro x y hn
    by_contra h
    have hh : ¬ (x ≠ b ∧ y ≠ b ∧ quadraticChar (ZMod p) (y 0 - x 0) = 1) := by
      rintro ⟨hx,hy,-⟩
      exact h ⟨by simpa [S] using hx, by simpa [S] using hy⟩
    exact hn (ite_eq_right hh)
  have inside (x y) (hx : x ∈ S) (hy : y ∈ S) :
      K x y = if quadraticChar (ZMod p) (y 0 - x 0) = 1 then 1 else 0 := by
    have he : (x ≠ b ∧ y ≠ b ∧ quadraticChar (ZMod p) (y 0 - x 0) = 1) ↔
        quadraticChar (ZMod p) (y 0 - x 0) = 1 :=
      ⟨fun h => h.2.2, fun h => ⟨(mem_erase.mp hx).1, (mem_erase.mp hy).1, h⟩⟩
    simp only [K, he]
  have hr (x) (hx : x ∈ S) : ((p : ℝ)-3)/2 ≤ ∑ y ∈ S, K x y := by
    have hx' : x ≠ b := (mem_erase.mp hx).1
    have he : ∑ y ∈ S, K x y = ∑ y ∈ S, if quadraticChar (ZMod p) (y 0 - x 0) = 1 then (1:ℝ) else 0 :=
      sum_congr rfl fun y hy => inside x y hx hy
    rw [he, sum_boole, filter_erase]
    exact hrow x hx'
  have hl (y) (hy : y ∈ S) : ((p : ℝ)-3)/2 ≤ ∑ x ∈ S, K x y := by
    have hy' : y ≠ b := (mem_erase.mp hy).1
    have he : ∑ x ∈ S, K x y = ∑ x ∈ S, if quadraticChar (ZMod p) (y 0 - x 0) = 1 then (1:ℝ) else 0 :=
      sum_congr rfl fun x hx => inside x y hx hy
    rw [he, sum_boole, filter_erase]
    exact hcol y hy'
  have hsub := (shift_one_label p (by omega)).subset (subset_univ S) (subset_univ S)
  have hop : OpBound S S (fun x y => K x y - 1/2) ((√(p : ℝ)+1)/2) := by
    apply hsub.congr
    intro x hx y hy
    simp [K, sqInd, isNzSq_iff_quadraticChar, (mem_erase.mp hx).1, (mem_erase.mp hy).1]
  have hpos : 0 < ((p : ℝ)-3)/2 := by
    have h : (3:ℝ) < p := by exact_mod_cast hp
    linarith
  rw [hμ]
  apply (maxCorr_kernelLaw_le K hK hZ S S hs hpos hpos (by positivity) hr hl hop).trans
  rw [← sq, Real.sqrt_sq hpos.le]
  apply le_of_eq
  field_simp

private theorem fold_start_gate : ∀ i : Fin 33,
    1 ≤ (foldCoeff i .one - 1) * (((pieceStart i).sqrt : ℚ) - 4) := by decide +kernel

/-- The normalized physical correlation fits each selected one-layer price. -/
theorem restricted_fold_price (i : Fin 33) {p : ℕ} (hp : pieceStart i ≤ p) :
    (√(p : ℝ)+1)/((p : ℝ)-3) ≤ (foldCoeff i .one : ℝ) * (√(p : ℝ))⁻¹ := by
  let a : ℝ := foldCoeff i .one
  let s := √(p : ℝ)
  have h36 : 36 < pieceStart i := by exact_mod_cast BlockAdapter.pieceStart_gt_36 i
  have hbase : 6 ≤ (pieceStart i).sqrt := Nat.le_sqrt.mpr (by omega)
  have hbr : (6:ℝ) ≤ (pieceStart i).sqrt := by exact_mod_cast hbase
  have hs : ((pieceStart i).sqrt:ℝ) ≤ s := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (Nat.sqrt_le' _).trans hp
  have ha := (Rat.cast_le (K := ℝ)).mpr (fold_start_gate i)
  push_cast at ha
  change 1 ≤ (a-1)*(_-4) at ha
  have hpos : 0 < a-1 := pos_of_mul_pos_left (b := ((pieceStart i).sqrt:ℝ)-4) (by linarith) (by linarith)
  have hgate : 1 ≤ (a-1)*(s-4) := ha.trans (mul_le_mul_of_nonneg_left (by linarith) hpos.le)
  have hsp : s^2 = p := Real.sq_sqrt (by positivity)
  have hpr : (3:ℝ) < p := by exact_mod_cast (show 3 < p by omega)
  change (s+1)/((p:ℝ)-3) ≤ a*s⁻¹
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (by linarith)]
  have hm := mul_le_mul_of_nonneg_right hgate (show 0 ≤ s+3 by linarith)
  have hx : (s-4)*(s+3) ≤ (p:ℝ)-3 := by nlinarith
  have hy := mul_le_mul_of_nonneg_left hx hpos.le
  nlinarith

end Sarkozy.RecordInduction.MiddleRow
