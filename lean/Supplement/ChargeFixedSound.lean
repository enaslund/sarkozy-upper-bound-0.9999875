module

public import Supplement.ChargeFixed

/-! Soundness of the signed integer enclosure arithmetic. -/

@[expose] public section

open Finset

namespace Sarkozy.RecordInduction.ChargeIntervals.Fixed

open Sarkozy.Certificates

set_option exponentiation.threshold 500

noncomputable def val (n : ℤ) : ℝ := (n:ℝ) / (D:ℝ)
def Fits : B → ℝ → Prop
  | none,_ => True
  | some b,x => val b.l ≤ x ∧ x ≤ val b.u

theorem D_pos : 0 < D := by change (0:ℤ) < (2:ℤ)^400; positivity
theorem D_real : 0 < (D:ℝ) := by exact_mod_cast D_pos

theorem lower_div (n m : ℤ) (h : 0 < m) : ((n/m : ℤ):ℝ) ≤ (n:ℝ)/m := by
  rw [le_div_iff₀ (by exact_mod_cast h)]
  exact_mod_cast Int.ediv_mul_le n (Int.ne_of_gt h)

theorem upper_div (n m : ℤ) (h : 0 < m) : (n:ℝ)/m ≤ ((-((-n)/m) : ℤ):ℝ) := by
  simpa [neg_div] using neg_le_neg (lower_div (-n) m h)

theorem val_mono {i j : ℤ} (h : i ≤ j) : val i ≤ val j :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) D_real.le

private theorem rat_eq (q : ℚ) : (q:ℝ) = (q.num:ℝ)/q.den := by exact_mod_cast (Rat.num_div_den q).symm

theorem fits_bound {l u : ℚ} {x : ℝ} (hl : (l:ℝ) ≤ x) (hu : x ≤ (u:ℝ)) : Fits (bound l u) x := by
  constructor
  · apply le_trans _ hl
    rw [rat_eq, val, div_le_iff₀ D_real]
    have h := lower_div (l.num*D) (l.den:ℤ) (by exact_mod_cast l.den_pos)
    unfold ratLo
    push_cast at h
    rw [div_mul_eq_mul_div]
    exact h
  · apply le_trans hu
    rw [rat_eq, val, le_div_iff₀ D_real, div_mul_eq_mul_div]
    have h := upper_div (u.num*D) (u.den:ℤ) (by exact_mod_cast u.den_pos)
    push_cast at h
    simpa [ratHi,neg_mul] using h

theorem fits_point (q : ℚ) : Fits (pt q) (q:ℝ) := fits_bound le_rfl le_rfl

variable {a b : B} {x y : ℝ}

theorem fits_plus (hx : Fits a x) (hy : Fits b y) : Fits (add a b) (x+y) := by
  cases a with | none => trivial | some a =>
  cases b with | none => trivial | some b =>
  change val (a.l+b.l) ≤ _ ∧ _ ≤ val (a.u+b.u)
  simpa only [val,Int.cast_add,add_div] using And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)

theorem fits_minus (hx : Fits a x) (hy : Fits b y) : Fits (sub a b) (x-y) := by
  cases a with | none => trivial | some a =>
  cases b with | none => trivial | some b =>
  change val (a.l-b.u) ≤ _ ∧ _ ≤ val (a.u-b.l)
  simpa only [val,Int.cast_sub,sub_div] using
    And.intro (sub_le_sub hx.1 hy.2) (sub_le_sub hx.2 hy.1)

theorem lo_corner {v i j : ℤ} (h : v ≤ i*j) : val (v/D) ≤ val i * val j := by
  apply (div_le_div_of_nonneg_right (lower_div v D D_pos) D_real.le).trans
  rw [val,val,div_mul_div_comm,div_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (mul_nonneg D_real.le D_real.le)

theorem hi_corner {v i j : ℤ} (h : i*j ≤ v) : val i * val j ≤ val (-((-v)/D)) := by
  apply le_trans _ (div_le_div_of_nonneg_right (upper_div v D D_pos) D_real.le)
  rw [val,val,div_mul_div_comm,div_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (mul_nonneg D_real.le D_real.le)

theorem fits_times (hx : Fits a x) (hy : Fits b y) : Fits (mul a b) (x*y) := by
  cases a with | none => trivial | some a =>
  cases b with | none => trivial | some b =>
  apply mul_corner_bounds hx hy
  · repeat' apply And.intro
    all_goals apply lo_corner; simp [min_le_iff]
  · repeat' apply And.intro
    all_goals apply hi_corner; simp [le_max_iff]

theorem fits_inv (hx : Fits a x) : Fits (recip a) x⁻¹ := by
  cases a with | none => trivial | some a =>
  by_cases h : 0 < a.l
  · have hl : 0 < val a.l := div_pos (by exact_mod_cast h) D_real
    have hx0 := hl.trans_le hx.1
    have hu := hx0.trans_le hx.2
    have hu' : (0:ℝ) < a.u := (div_pos_iff_of_pos_right D_real).mp hu
    have huI : 0 < a.u := by exact_mod_cast hu'
    rw [show recip (some a) = some ⟨D*D/a.u, -(-(D*D)/a.l)⟩ by simp [recip,h]]
    constructor
    · apply le_trans _ (inv_anti₀ hx0 hx.2)
      apply (div_le_div_of_nonneg_right (lower_div (D*D) _ huI) D_real.le).trans
      unfold val
      push_cast
      rw [inv_div]
      field_simp
      exact le_rfl
    · apply (inv_anti₀ hl hx.1).trans
      apply le_trans _ (div_le_div_of_nonneg_right (upper_div (D*D) _ h) D_real.le)
      unfold val
      push_cast
      rw [inv_div]
      field_simp
      exact le_rfl
  · simp [recip,h,Fits]

theorem fits_quotient (hx : Fits a x) (hy : Fits b y) : Fits (div a b) (x/y) := by
  simpa [div,div_eq_mul_inv] using fits_times hx (fits_inv hy)

theorem fits_positivePart (hx : Fits a x) : Fits (pos a) (max 0 x) := by
  cases a with | none => trivial | some a =>
  change val (max 0 a.l) ≤ _ ∧ _ ≤ val (max 0 a.u)
  have f (n : ℤ) : val (max 0 n) = max 0 (val n) := by
    unfold val
    rw [Int.cast_max, Int.cast_zero, ← max_div_div_right D_real.le, zero_div]
  rw [f,f]
  exact ⟨max_le_max_left 0 hx.1,max_le_max_left 0 hx.2⟩

theorem fits_power (hx : Fits a x) (n : ℕ) : Fits (pow a n) (x^n) := by
  induction n with
  | zero => simpa [pow] using fits_point 1
  | succ n ih => simpa only [pow,pow_succ] using fits_times ih hx

theorem fits_floor (hx : Fits a x) : Fits (floor a) (⌊x⌋₊:ℕ) := by
  cases a with | none => trivial | some a =>
  have eqFloor (n : ℤ) : val ((max 0 (n/D))*D) = (⌊val n⌋₊:ℕ) := by
    unfold val
    have hf : ⌊(n:ℝ)/(D:ℝ)⌋ = n/D := by
      have he := Rat.floor_cast (α := ℝ) ((n:ℚ)/(grid:ℚ))
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast, Rat.floor_intCast_div_natCast, Int.cast_natCast] using he
    rw [Int.cast_mul,mul_div_cancel_right₀ _ D_real.ne', ← Int.floor_toNat,hf]
    norm_cast
    omega
  change val ((max 0 (a.l/D))*D) ≤ _ ∧ _ ≤ val ((max 0 (a.u/D))*D)
  rw [eqFloor,eqFloor]
  exact ⟨by exact_mod_cast Nat.floor_le_floor hx.1, by exact_mod_cast Nat.floor_le_floor hx.2⟩

theorem of_below {q : ℚ} (hx : Fits a x) (h : below a q = true) : x ≤ (q:ℝ) := by
  cases a with
  | none => simp [below] at h
  | some a =>
    simp [below] at h
    apply hx.2.trans
    rw [val,rat_eq,div_le_div_iff₀ D_real (by exact_mod_cast q.den_pos)]
    exact_mod_cast h

theorem of_above {q : ℚ} (hx : Fits a x) (h : above a q = true) : (q:ℝ) ≤ x := by
  cases a with
  | none => simp [above] at h
  | some a =>
    simp [above] at h
    apply le_trans _ hx.1
    rw [val,rat_eq,div_le_div_iff₀ (by exact_mod_cast q.den_pos) D_real]
    exact_mod_cast h

end Sarkozy.RecordInduction.ChargeIntervals.Fixed
