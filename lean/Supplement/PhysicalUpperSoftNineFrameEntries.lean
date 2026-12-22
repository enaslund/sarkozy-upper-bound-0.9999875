module

public import Supplement.PhysicalUpperSoftNineFrameTable
public import Sarkozy.PositiveRoots.CoherentFrameNumerics

/-! Rounded, certified estimates for a single off-diagonal Gram entry of the
physical common dictionary. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Frame
open Finset Sarkozy.SpectralC Sarkozy.SpectralD
open scoped BigOperators symmDiff

private theorem small_card (S : Finset I) : S.card≤9 :=
  (card_le_univ S).trans (by decide)

private theorem lead_le (n : ℕ) : lead n≤n := by unfold lead; split <;> omega

private theorem mixed_tenth {p : ℕ} [Fact p.Prime] (hp : 2^47≤p) (i : I) (S : Finset I) (hm : 2≤S.card) :
    mixed p i S≤(mixedTenth i S:ℝ)/10*rp p := by
  let q := (p:ℝ)⁻¹
  let r := rp p
  have hr := radius hp
  have hq : 0≤q := by dsimp [q]; positivity
  have hqr : q≤(1/8000000)*r := q_le_r p hp
  have hq2 : q = r^2 := rp_sq.symm
  have h9 := small_card S
  have hm2 : (2:ℝ)≤S.card := by exact_mod_cast hm
  have hm9 : (S.card:ℝ)≤9 := by exact_mod_cast h9
  have hm1 : 0 ≤ (S.card:ℝ)-1 := by linarith
  by_cases h : i∈S
  · simp only [mixed,mixedTenth,h,ite_true]
    rw [add_comm ((p:ℝ)⁻¹*_) _]
    apply rounded_root hp (lead (S.card-1)) 0 ((lead_le _).trans (by omega)) (by decide)
    · exact add_nonneg (PositiveRoots.CoherentFrame.aConst_nonneg _) hq
    · change aConst p (S.card-1)+q≤_
      linarith only [a_upper (p:=p) (S.card-1),hqr,hr.1]
    · have hg := mul_le_mul_of_nonneg_right (show (S.card:ℝ)-1≤8 by linarith) hr.1
      have h1 : ((S.card:ℝ)-1)*r≤1/100 := by dsimp [r]; linarith
      have h2 := pow_le_pow_left₀ (mul_nonneg hm1 hr.1) h1 2
      change q*(((S.card:ℝ)-1)*r)^2≤_
      have h3 := mul_le_mul_of_nonneg_left h2 hq
      linarith
  · simp only [mixed,mixedTenth,h,ite_false]
    rw [←mul_pow]
    apply rounded_root hp 1 (S.card^2) (by decide) ((Nat.pow_le_pow_left h9 2))
        (r*(1+((S.card:ℝ)-1)*r)) ((S.card:ℝ)^2*q)
    · exact mul_nonneg hr.1 (by nlinarith [mul_nonneg hm1 hr.1])
    · have hmR := mul_le_mul_of_nonneg_right (show (S.card:ℝ)-1≤8 by linarith) hr.1
      have h := mul_le_mul_of_nonneg_left (show 1+((S.card:ℝ)-1)*r≤1+1/10000 by dsimp [r]; linarith) hr.1
      simpa [mul_comm] using h
    · push_cast
      linarith [hq]

private theorem joined_tenth {p : ℕ} [Fact p.Prime] (hp : 2^47≤p) (k : Fin 3) (S T : Finset I)
    (hs : 2≤S.card) (ht : 2≤T.card) : joined p k S T ≤ (joinedTenth k S T:ℝ)/10*rp p := by
  let q := (p:ℝ)⁻¹
  let r := rp p
  let d := (S ∆ T).card
  let t := degree k (pivot k (S ∆ T))
  let B := 2^t-1
  have hq : 0≤q := by dsimp [q]; positivity
  have hqr : q≤(1/8000000)*r := q_le_r p hp
  have hr := radius hp
  have htc : t≤3 := degree_le k _
  have hpow : (2:ℕ)^t≤8 := Nat.pow_le_pow_right (by decide) htc
  have hlow : 1≤(2:ℕ)^t := Nat.one_le_two_pow
  have hB : (B:ℝ)=(2:ℝ)^t-1 := by simp [B,Nat.cast_sub hlow]
  have powR : (2:ℝ)^t≤8 := by exact_mod_cast hpow
  have hs0 : (2:ℝ)≤S.card := by exact_mod_cast hs
  have ht0 : (2:ℝ)≤T.card := by exact_mod_cast ht
  have hs9 : (S.card:ℝ)≤9 := by exact_mod_cast small_card S
  have ht9 : (T.card:ℝ)≤9 := by exact_mod_cast small_card T
  have hi9 : ((S∩T).card:ℝ)≤9 := by exact_mod_cast small_card (S∩T)
  let a : ℝ := ((S∩T).card:ℝ)+((S.card:ℝ)-1)*((T.card:ℝ)-1)
  have ha0 : 0≤a := add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by linarith) (by linarith))
  have ha : a≤73 := by
    have h1 := mul_le_mul (show (S.card:ℝ)-1≤8 by linarith) (show (T.card:ℝ)-1≤8 by linarith)
      (show 0≤(T.card:ℝ)-1 by linarith) (by norm_num : (0:ℝ)≤8)
    dsimp [a]; linarith
  apply rounded_root hp (lead d) B ((lead_le _).trans (small_card _)) (by dsimp [B]; omega)
      (aConst p d+a*q) (q*(density k (pivot k (S ∆ T))-1))
  · exact add_nonneg (PositiveRoots.CoherentFrame.aConst_nonneg _) (mul_nonneg ha0 hq)
  · have hx := mul_le_mul_of_nonneg_right ha hq
    linarith only [a_upper (p:=p) d,hx,hqr,hr.1]
  · rw [hB,mul_comm q]
    apply (mul_le_mul_of_nonneg_right (show density k (pivot k (S ∆ T))-1≤2^t-1+1/10000 by
      change (2:ℝ)^t*(1000001/1000000)-1≤_
      linarith only [powR]) hq).trans_eq
    ring

theorem price_rounded {p : ℕ} [Fact p.Prime] (hp : 2^47≤p) (k : Fin 3) (D : Finset (Finset I))
    (hd : D ⊆ Sarkozy.SpectralD.StarMatrix.supports I) (a b : I ⊕ D) :
    price p k a b ≤ (priceTenth k a b:ℝ)/10*rp p := by
  have size (S : D) : 2≤S.val.card := (mem_filter.mp (hd S.property)).2
  cases a with
  | inl i =>
    cases b with
    | inl j => exact single_tenth hp
    | inr S => exact mixed_tenth hp i S (size S)
  | inr S =>
    cases b with
    | inl i => exact mixed_tenth hp i S (size S)
    | inr T => exact joined_tenth hp k S T (size S) (size T)

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Frame
