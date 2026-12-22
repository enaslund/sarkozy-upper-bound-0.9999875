module

public import Supplement.FarBandPlanFast

/-! The natural-endpoint replay reproduces the signed dyadic operations on
ordered nonnegative intervals. -/

@[expose] public section

namespace Sarkozy.RecordInduction.ChargeIntervals.Fixed.Fast

set_option exponentiation.threshold 500

structure Enc (a : Interval) (b : B) : Prop where
  ord : a.lo ≤ a.hi
  eq_some : b = some ⟨a.lo,a.hi⟩

theorem enc_read {b : B} {a : Interval} (h : readInterval b = some a) : Enc a b := by
  cases b with
  | none => simp [readInterval] at h
  | some b =>
    by_cases h₀ : 0 ≤ b.l ∧ b.l ≤ b.u
    · simp [readInterval,h₀] at h
      subst a
      exact ⟨Int.toNat_le_toNat h₀.2, by simp [Int.toNat_of_nonneg h₀.1,Int.toNat_of_nonneg (h₀.1.trans h₀.2)]⟩
    · simp [readInterval,h₀] at h

theorem enc_add {a b : Interval} {x y : B} (ha : Enc a x) (hb : Enc b y) :
    Enc (addI a b) (add x y) := by
  refine ⟨Nat.add_le_add ha.ord hb.ord, ?_⟩
  simp [ha.eq_some,hb.eq_some,addI,add]

private theorem ceil_eq (m n : Nat) (hn : 0 < n) :
    (((m+(n-1))/n : ℕ) : ℤ) = -(-(m:ℤ)/(n:ℤ)) := by
  have hn' : (0:ℤ) < n := by exact_mod_cast hn
  have hl := Int.ediv_mul_le (-(m:ℤ)) hn'.ne'
  have hr := Int.lt_ediv_add_one_mul_self (-(m:ℤ)) hn'
  rw [Int.natCast_ediv, Int.natCast_add, Int.natCast_sub (by omega : 1 ≤ n)]
  apply (Int.ediv_eq_iff_of_pos hn').2
  constructor <;> push_cast <;> nlinarith

private theorem grid_posN : 0 < grid := Nat.two_pow_pos 400

private theorem enc_ceil_mul (a b : Nat) :
    ((upperMul a b : Nat):ℤ) = -(-((a:ℤ)*b)/D) := by
  rw [upperMul,Nat.shiftRight_eq_div_pow]
  change (((_+(grid-1))/grid : ℕ):ℤ) = _
  simpa only [Nat.cast_mul] using ceil_eq (a*b) grid grid_posN

private theorem enc_floor_mul (a b : Nat) :
    ((lowerMul a b : Nat):ℤ) = (a:ℤ)*b/D := by
  simp [lowerMul,Nat.shiftRight_eq_div_pow,D,grid,Int.natCast_ediv]

theorem enc_mul {a b : Interval} {x y : B} (ha : Enc a x) (hb : Enc b y) :
    Enc (mulI a b) (mul x y) := by
  refine ⟨?_, ?_⟩
  · change lowerMul a.lo b.lo ≤ upperMul a.hi b.hi
    rw [lowerMul,upperMul,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_div_right ((Nat.mul_le_mul ha.ord hb.ord).trans (Nat.le_add_right ..))
  have h₁ : (a.lo : ℤ)*b.lo ≤ (a.lo : ℤ)*b.hi := by exact_mod_cast Nat.mul_le_mul_left a.lo hb.ord
  have h₂ : (a.lo : ℤ)*b.lo ≤ (a.hi : ℤ)*b.lo := by exact_mod_cast Nat.mul_le_mul_right b.lo ha.ord
  have h₃ : (a.lo : ℤ)*b.hi ≤ (a.hi : ℤ)*b.hi := by exact_mod_cast Nat.mul_le_mul_right b.hi ha.ord
  have h₄ : (a.hi : ℤ)*b.lo ≤ (a.hi : ℤ)*b.hi := by exact_mod_cast Nat.mul_le_mul_left a.hi hb.ord
  simp [ha.eq_some,hb.eq_some,mul,mulI,min_eq_left h₄, min_eq_left (le_min h₁ h₂),
    max_eq_right h₄,max_eq_right h₃,max_eq_right (h₁.trans h₃),enc_ceil_mul,enc_floor_mul]

theorem enc_jump {a b : Interval} {x y : B} (ha : Enc a x) (hb : Enc b y) :
    Enc (jumpI a b) (pos (sub x y)) := by
  refine ⟨by have := ha.ord; have := hb.ord; change a.lo-b.hi ≤ a.hi-b.lo; omega, ?_⟩
  simp [ha.eq_some,hb.eq_some,jumpI,pos,sub]
  omega

theorem enc_inv {a : Interval} {x : B} (ha : Enc a x) (h₀ : 0 < a.lo) :
    Enc (invI a) (recip x) := by
  refine ⟨(Nat.div_le_div_left ha.ord h₀).trans (Nat.div_le_div_right (Nat.le_add_right ..)), ?_⟩
  simp [ha.eq_some,recip,invI,h₀.ne',Int.natCast_ediv,ceil_eq _ _ h₀,D,pow_two]

theorem enc_pow {a : Interval} {x : B} (ha : Enc a x) (n : ℕ) : Enc (powI a n) (pow x n) := by
  induction n with
  | zero => exact ⟨le_rfl,by simp [powI,pow,pt,bound,ratLo,ratHi,D]⟩
  | succ n ih => exact enc_mul ih ha

end Sarkozy.RecordInduction.ChargeIntervals.Fixed.Fast
