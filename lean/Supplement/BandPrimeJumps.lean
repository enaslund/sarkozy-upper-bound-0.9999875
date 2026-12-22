module

public import Supplement.BandPrimeCounts
public import Sarkozy.Misc.CellChargeSanity

/-! Exact finite tests for the Chebyshev estimate on the published upper bands.
Between primes congruent to three modulo four the Chebyshev function is constant.
Its upper and lower tests take place on opposite sides of each logarithmic jump. -/

@[expose] public section

namespace Sarkozy.RecordInduction.UpperPrice

open Finset Sarkozy.PartV Sarkozy.Misc Sarkozy.NumericalFields Sarkozy.PartVLaws Sarkozy.BlockSpecPaper

noncomputable def bandTolerance (i : Fin 310) : ℝ := 2411 / (5000000 * Real.log (bandOf i).1)

private theorem tolerance_nonneg (i : Fin 310) : 0 ≤ bandTolerance i :=
  div_nonneg (by norm_num) (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [bandX_pos i])))

private theorem theta_step (n : ℕ) :
    Target.theta4 ((n+1:ℕ):ℝ) 3 = Target.theta4 n 3 + c3 (n+1) := by
  simp only [theta4_three_eq, Nat.floor_natCast, ← range_succ_eq_Icc_zero, sum_range_succ]

private theorem theta_floor (t : ℝ) : Target.theta4 (⌊t⌋₊ : ℕ) 3 = Target.theta4 t 3 := by
  simp only [theta4_three_eq, Nat.floor_natCast]

/-- Boundary tests and the two one-sided tests at each interior prime jump. -/
structure BandJumpBounds : Prop where
  left : ∀ i, Target.theta4 (bandOf i).1 3 ≤ (1/2 + bandTolerance i) * (bandOf i).1
  right : ∀ i, (1/2 - bandTolerance i) * (bandOf i).2 ≤ Target.theta4 (bandOf i).2 3
  jump : ∀ i (q : ℕ), (bandOf i).1 < q → q ≤ (bandOf i).2 → q.Prime → q % 4 = 3 →
    Target.theta4 q 3 ≤ (1/2 + bandTolerance i) * q ∧
      (1/2 - bandTolerance i) * q ≤ Target.theta4 q 3 - Real.log q

private theorem lower_before (H : BandJumpBounds) (i : Fin 310) (n : ℕ)
    (hn : (bandOf i).1 ≤ n) (hY : n+1 ≤ (bandOf i).2)
    (h : (1/2 - bandTolerance i) * (n+1 : ℕ) ≤ Target.theta4 ((n+1 : ℕ) : ℝ) 3) :
    (1/2 - bandTolerance i) * (n+1 : ℕ) ≤ Target.theta4 n 3 := by
  by_cases hp : (n+1).Prime ∧ (n+1) % 4 = 3
  · have hh := (H.jump i (n+1) (by omega) hY hp.1 hp.2).2
    rwa [theta_step, c3, ite_eq_left hp, add_sub_cancel_right] at hh
  · rwa [theta_step, c3, ite_eq_right hp, add_zero] at h

private theorem lower_nat (H : BandJumpBounds) (i : Fin 310) (n : ℕ)
    (hx : (bandOf i).1 ≤ n) (hy : n ≤ (bandOf i).2) :
    (1/2 - bandTolerance i) * n ≤ Target.theta4 n 3 := by
  by_cases hn : n = (bandOf i).2
  · subst n; exact H.right i
  have h := lower_before H i n hx (by omega)
    (lower_nat H i (n+1) (by omega) (by omega))
  by_cases hsign : 0 ≤ 1/2 - bandTolerance i
  · exact (mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.le_succ n)) hsign).trans h
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hsign) (Nat.cast_nonneg _)).trans (theta4_nonneg _ _)
termination_by (bandOf i).2 - n

private theorem upper_nat (H : BandJumpBounds) (i : Fin 310) (n : ℕ)
    (hx : (bandOf i).1 ≤ n) (hy : n ≤ (bandOf i).2) :
    Target.theta4 n 3 ≤ (1/2 + bandTolerance i) * n := by
  induction n, hx using Nat.le_induction with
  | base => exact H.left i
  | succ n hn ih =>
    by_cases hp : (n+1).Prime ∧ (n+1)%4 = 3
    · exact (H.jump i _ (by omega) hy hp.1 hp.2).1
    · rw [theta_step]
      simp only [c3, hp, ↓reduceIte, add_zero]
      exact (ih (by omega)).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ n)
        (by linarith [tolerance_nonneg i]))

theorem BandJumpBounds.toBandPrimeCounts (H : BandJumpBounds) : BandPrimeCounts := by
  intro i t hX hY
  have ht0 : 0 ≤ t := (Nat.cast_nonneg _).trans hX
  let n := ⌊t⌋₊
  have hx : (bandOf i).1 ≤ n := (Nat.le_floor_iff ht0).mpr hX
  have hnt : (n:ℝ) ≤ t := Nat.floor_le ht0
  have hy : n ≤ (bandOf i).2 := by exact_mod_cast hnt.trans hY
  have hc : Target.theta4 t 3 = Target.theta4 n 3 := (theta_floor t).symm
  have hu := (upper_nat H i n hx hy).trans (mul_le_mul_of_nonneg_left hnt (by linarith [tolerance_nonneg i]))
  have hl : (1/2 - bandTolerance i) * t ≤ Target.theta4 n 3 := by
    by_cases he : n = (bandOf i).2
    · rw [le_antisymm hY (he ▸ hnt), he]
      exact H.right i
    have hl := lower_before H i n hx (by omega) (lower_nat H i (n+1) (by omega) (by omega))
    by_cases hsign : 0 ≤ 1/2 - bandTolerance i
    · apply (mul_le_mul_of_nonneg_left _ hsign).trans hl
      exact_mod_cast (Nat.lt_floor_add_one t).le
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hsign) ht0).trans (theta4_nonneg _ _)
  rw [hc, abs_le]
  change - (bandTolerance i * t) ≤ _ ∧ _ ≤ bandTolerance i * t
  constructor <;> linarith only [hu,hl]

/-- The finite jump tests lose no slack relative to the continuous estimate.
At a prime the lower test uses the value immediately before the jump. -/
theorem BandPrimeCounts.jumpBounds (H : BandPrimeCounts) : BandJumpBounds := by
  have bounds (i : Fin 310) (t : ℝ) (hx : (bandOf i).1 ≤ t) (hy : t ≤ (bandOf i).2) :
      (1/2-bandTolerance i)*t ≤ Target.theta4 t 3 ∧ Target.theta4 t 3 ≤ (1/2+bandTolerance i)*t := by
    have h := abs_le.mp (H i t hx hy)
    change - (bandTolerance i * t) ≤ _ ∧ _ ≤ bandTolerance i * t at h
    constructor <;> linarith only [h.1,h.2]
  refine ⟨fun i => (bounds i _ le_rfl (bandXY i).le).2,
    fun i => (bounds i _ (bandXY i).le le_rfl).1, ?_⟩
  rintro i (_ | n) hX hY hp hm
  · omega
  have hxn : (bandOf i).1 ≤ n := by omega
  refine ⟨(bounds i _ (by exact_mod_cast hX.le) (by exact_mod_cast hY)).2, ?_⟩
  rw [theta_step, c3, ite_eq_left (And.intro hp hm), add_sub_cancel_right]
  let I := Set.Ico (n : ℝ) (n+1)
  have hclos : (n+1 : ℝ) ∈ closure I := by
    rw [show closure I = Set.Icc (n:ℝ) (n+1) from closure_Ico (by linarith)]
    exact ⟨by linarith, le_rfl⟩
  push_cast
  apply ContinuousWithinAt.closure_le (f := fun y : ℝ => (1/2-bandTolerance i)*y)
    (g := fun _ => Target.theta4 n 3) hclos (by fun_prop) (by fun_prop)
  intro y hy
  have hf : ⌊y⌋₊ = n := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hy.1)).mpr ⟨hy.1,hy.2⟩
  have ht := (bounds i y ((by exact_mod_cast hxn : ((bandOf i).1:ℝ) ≤ n).trans hy.1)
    (hy.2.le.trans (by exact_mod_cast hY))).1
  rwa [← theta_floor y, hf] at ht

end Sarkozy.RecordInduction.UpperPrice
