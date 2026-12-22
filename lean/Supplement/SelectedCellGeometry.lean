module

public import Supplement.SelectedStageData
public import Supplement.UpperChargeCells
public import Sarkozy.Misc.PieceCharge
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Real-variable bounds for the price of a middle geometric cell at the
selected anchor, using the logarithm series in degree two and the price chord
in degree three. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Selected.StagePrice.Cells

open Finset Sarkozy.Misc

noncomputable def logMajor (z : ℝ) : ℝ :=
  (∑ k ∈ range 20, z^(k+1)/((k:ℝ)+1)) + 2*z^21

theorem log_ratio_le {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hz : (v-u)/v ≤ 1/2) :
    Real.log (v/u) ≤ logMajor ((v-u)/v) := by
  let z := (v-u)/v
  have hv : 0 < v := hu.trans_le huv
  have hz0 : 0 ≤ z := div_nonneg (sub_nonneg.mpr huv) hv.le
  have hz' : z ≤ 1/2 := hz
  have h := Real.abs_log_sub_add_sum_range_le (x := z)
    (show |z| < 1 by rw [abs_of_nonneg hz0]; linarith) 20
  rw [abs_of_nonneg hz0] at h
  have hi : 1-z = u/v := by dsimp [z]; field_simp; ring
  have herr : z^21/(1-z) ≤ 2*z^21 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (pow_nonneg hz0 21) (show 0 ≤ 1-2*z by linarith)]
  have hlow := (abs_le.mp (h.trans herr)).1
  rw [hi,Real.log_div hu.ne' hv.ne'] at hlow
  unfold logMajor
  change Real.log (v/u) ≤ (∑ k ∈ range 20, z^(k+1)/((k:ℝ)+1)) + 2*z^21
  rw [Real.log_div hv.ne' hu.ne']
  linarith

noncomputable def term (three : Bool) (u v pi g jump e : ℝ) : ℝ :=
  let s : ℝ := if three then 3/2 else 1
  let w := v-u
  let radius := Real.exp (-((s-1)*u))
  let integral := if three then UpperPrice.chordLeft (1/2) w / u + UpperPrice.chordRight (1/2) w / v
                  else logMajor (w/v)
  radius * (pi * Real.exp (-u) + (1/2+e)*g*integral + 2*e*jump/u)

/-- The partial-summation price of a piece is at most the finite sum of its
scalar cell terms, including the first boundary and all positive jumps of g. -/
theorem cellBound_le_terms (Q : MiddlePiece) (three : Bool) (hn : 0 < Q.n) (hx : 1 < Q.x 0)
    (hxy : ∀ j < Q.n, Q.x j < Q.x (j+1))
    (hz : ∀ j < Q.n, (Real.log (Q.x (j+1))-Real.log (Q.x j))/Real.log (Q.x (j+1)) ≤ 1/2) :
    let e := 2411/(5000000*Real.log (Q.x 0))
    let g := cellG (anchor:ℝ) Q.x Q.nc
    cellBound Q (anchor:ℝ) (if three then 3/2 else 1) e ≤
      ∑ j ∈ range Q.n, term three (Real.log (Q.x j)) (Real.log (Q.x (j+1)))
        (cellPi (anchor:ℝ) Q.x Q.nc j) (g j) (UpperPrice.cellJump g j) e := by
  intro e g
  let s : ℝ := if three then 3/2 else 1
  let pi := cellPi (anchor:ℝ) Q.x Q.nc
  have he : 0 ≤ e := by dsimp [e]; positivity [Real.log_pos hx]
  have hg (j) : 0 ≤ g j := div_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)
  have hxs : ∀ j ≤ Q.n, 1 < Q.x j := by
    intro j
    induction j with
    | zero => exact fun _ => hx
    | succ j ih => exact fun hj => (ih (by omega)).trans (hxy j (by omega))
  calc _ = ∑ j ∈ range Q.n, (pi j * Q.x j ^ (-s) +
      (1/2+e)*(g j * cellIntegral s (Q.x j) (Q.x (j+1))) +
      e*(2*UpperPrice.cellJump g j * (Q.x j ^ (1-s) / Real.log (Q.x j)))) := by
          unfold cellBound
          rw [ite_eq_right hn.ne', UpperPrice.cellEdge_eq_sum hn Q.x g s (hg 0)]
          simp only [sum_add_distrib, ← mul_sum]
          rfl
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      have hxj := hxs j hj'.le
      have hpos := zero_lt_one.trans hxj
      let u := Real.log (Q.x j)
      let v := Real.log (Q.x (j+1))
      let R := Real.exp (-((s-1)*u))
      let I := if three then UpperPrice.chordLeft (1/2) (v-u)/u + UpperPrice.chordRight (1/2) (v-u)/v
                else logMajor ((v-u)/v)
      have hmain : cellIntegral s (Q.x j) (Q.x (j+1)) ≤ R*I := by
        cases three
        · simp only [s,I,R,Bool.false_eq_true,↓reduceIte,sub_self,zero_mul,neg_zero,Real.exp_zero,one_mul]
          rw [cellIntegral_one hxj (hxy j hj').le]
          exact log_ratio_le (Real.log_pos hxj) (Real.log_le_log hpos (hxy j hj').le) (hz j hj')
        · have h := UpperPrice.cellIntegral_le_price_chord (s := 3/2) hxj (hxy j hj') (by norm_num)
          norm_num only [show (3/2:ℝ)-1=1/2 by norm_num] at h
          simpa only [s,R,I,u,v,↓reduceIte, show (3/2:ℝ)-1=1/2 by norm_num, mul_one_div] using h
      have hpow : Q.x j ^ (1-s) = R := by
        rw [Real.rpow_def_of_pos hpos]
        dsimp [R,u]
        congr 1
        ring
      have hres : Q.x j ^ (-s) = R * Real.exp (-u) := by
        rw [Real.rpow_def_of_pos hpos]
        dsimp [R,u]
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hpow,hres]
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmain (hg j))
        (show 0 ≤ 1/2+e by linarith)
      apply (add_le_add (add_le_add le_rfl hmul) le_rfl).trans_eq
      change _ = R*(pi j*Real.exp (-u)+(1/2+e)*g j*I+2*e*UpperPrice.cellJump g j/u)
      dsimp only [u]
      ring

end Sarkozy.RecordInduction.Selected.StagePrice.Cells
