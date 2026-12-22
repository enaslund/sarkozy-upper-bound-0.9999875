module

public import Supplement.PhysicalUpperStrictPrices

/-! A direct lower bound on the strict SS mass by the exact target count.
Both halves here are uniform on all injective nine-tuples. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Strict
open Finset

variable {p : ℕ} [Fact p.Prime] [Nonempty (Half (ZMod p))]

noncomputable def rowMass (φ : Pattern) (x : Half (ZMod p)) : ℝ :=
  (FiniteLaw.uniform (Half (ZMod p))).expect (fun y => 64*(indicator φ x y:ℝ))

noncomputable def normalizer (p : ℕ) [Fact p.Prime] [Nonempty (Half (ZMod p))] (φ : Pattern) : ℝ :=
  (FiniteLaw.uniform (Half (ZMod p))).expect (rowMass φ)

omit [Nonempty (Half (ZMod p))] in
private theorem full_card (φ : Pattern) :
    Fintype.card (Half (ZMod p)) = p.descFactorial 3 * (p-3).descFactorial 6 := by
  have h := count_completions (F:=ZMod p) (target φ) (univ : Finset (Fin 3 ↪ ZMod p))
  simpa [Fintype.card_embedding_eq,ZMod.card] using h

theorem rowMass_eq (φ : Pattern) (x : Half (ZMod p)) (hp : 9≤p) :
    rowMass φ x=64*(targetCount true (pins true φ x 0) (pins true φ x 1) (pins true φ x 2):ℝ)/(p.descFactorial 3:ℝ) := by
  unfold rowMass
  rw [FiniteLaw.expect_const_mul,FiniteLaw.expect_uniform,←Nat.cast_sum,←mass_row,mass_eq,ZMod.card,full_card φ]
  have h : ((p-3).descFactorial 6:ℝ)≠0 := Nat.cast_ne_zero.mpr
    (Nat.descFactorial_pos.mpr (by omega)).ne'
  push_cast
  field_simp

omit [Nonempty (Half (ZMod p))] in
private theorem target_lower (φ : Pattern) (x : Half (ZMod p)) (hp : 166≤p) (h3 : p%4=3) :
    (1-33/(p:ℝ))*(p:ℝ)^3 ≤ 64*(targetCount true (pins true φ x 0) (pins true φ x 1) (pins true φ x 2):ℝ) := by
  let a := pins true φ x
  let k : ℤ := ((p:ℤ)-3)/4
  have hk : 4*k=(p:ℤ)-3 := by dsimp [k]; omega
  have hr := target_range true (F:=ZMod p) (by rw [ZMod.ringChar_zmod_n]; omega) (by rwa [ZMod.card])
    (by rw [ZMod.card]; omega) (a 0) (a 1) (a 2) (a.injective.ne (by decide))
      (a.injective.ne (by decide)) (a.injective.ne (by decide))
  rw [ZMod.card] at hr
  have hc : (k:ℝ)*((k:ℝ)-1)*((k:ℝ)-2) ≤ (targetCount true (a 0) (a 1) (a 2):ℝ) := by exact_mod_cast hr.1
  have he : 4*(k:ℝ)=(p:ℝ)-3 := by exact_mod_cast hk
  have h : (166:ℝ) ≤ p := by exact_mod_cast hp
  have hpos : (0:ℝ)<p := by linarith
  have hk₀ : 0≤(k:ℝ)-2 := by linarith
  have hs : ((k:ℝ)-2)^3 ≤ (k:ℝ)*((k:ℝ)-1)*((k:ℝ)-2) := by
    rw [pow_succ,pow_two]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) (by linarith) hk₀ (by linarith)) hk₀
  have e : (1-33/(p:ℝ))*(p:ℝ)^3 ≤ (p-11:ℝ)^3 := by
    field_simp; nlinarith [mul_nonneg (show (0:ℝ) ≤ p-166 by linarith) hpos.le]
  calc _ ≤ ((p:ℝ)-11)^3 := e
       _ = 64*((k:ℝ)-2)^3 := by rw [show (p:ℝ)-11=4*((k:ℝ)-2) by linarith]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (hs.trans hc) (by norm_num)

theorem row_lower (φ : Pattern) (x : Half (ZMod p)) (hp : 166≤p) (h3 : p%4=3) :
    1-33/(p:ℝ) ≤ rowMass φ x := by
  rw [rowMass_eq φ x (by omega),le_div_iff₀ (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega)))]
  apply LE.le.trans _ (target_lower φ x hp h3)
  have h : (166:ℝ)≤p := by exact_mod_cast hp
  have hd : (p.descFactorial 3:ℝ) ≤ (p:ℝ)^3 := by exact_mod_cast Nat.descFactorial_le_pow p 3
  exact mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith)))

theorem normalizer_lower (φ : Pattern) (hp : 166≤p) (h3 : p%4=3) :
    1-33/(p:ℝ) ≤ normalizer p φ := by
  unfold normalizer
  exact (FiniteLaw.uniform (Half (ZMod p))).const_le_expect (fun x => row_lower φ x hp h3)

theorem paper_normalizer (φ : Pattern) (hp : 166≤p) (h3 : p%4=3) :
    Prices.mass (√(p:ℝ))⁻¹ ≤ normalizer p φ := by
  apply LE.le.trans _ (normalizer_lower φ hp h3)
  have hs : ((√(p:ℝ))⁻¹)^2 = 1/(p:ℝ) := by rw [inv_pow,Real.sq_sqrt (by positivity),one_div]
  have h : 192 ≤ Prices.remainderRate (√(p:ℝ))⁻¹ := by unfold Prices.remainderRate; linarith only [show 0≤102/(1-8*((√(p:ℝ))⁻¹)^2)^2 by positivity]
  unfold Prices.mass
  rw [hs]
  have hh := mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ)≤1/p)
  rw [div_eq_mul_one_div (33:ℝ)]
  linarith only [hh,show (0:ℝ)≤1/p by positivity]

end Sarkozy.RecordInduction.UpperRepair.Nine.Strict
