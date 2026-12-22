module

public import Sarkozy.DensityMoments.PacketsBridge
public import Sarkozy.DensityMoments.NonrootPacket

/-! The combined generic middle increment has a single bad-fraction bound on all 33 pieces.
The lower bound for the two good masses retains the deleted merge records and only the leading
six skew merge terms. No histogram subrow is needed at block log-size at most 570. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Production

open Sarkozy.DensityMoments Sarkozy.DensityUpgrade

/-- The constant-diagonal mass, divided by `r³`, for both polarities of the generic packet.
Here `r` is the reciprocal square root of the least prime. -/
noncomputable def middleCombinedBad (P : PieceData) (r : ℝ) : ℝ :=
  (P.A:ℝ)*r + 2*(P.wC:ℝ)*(r/(1-r^2))^2 + 2*(P.wC:ℝ)*(r/(1-r^2))

/-- Lower bound on the nonconstant mass divided by `r³`. -/
def middleCombinedGood (P : PieceData) : ℚ := P.c + 6*P.wR

private def rationalBadCeiling (P : PieceData) : ℚ :=
  let R : ℚ := 1/P.sqrtX
  let t := (1001/1000)*R
  P.A*R + 2*P.wC*t^2 + 2*P.wC*t

set_option maxHeartbeats 800000 in
private theorem combined_ceiling_check : ∀ i : Fin 33,
    let P := packetPiece i
    1000 ≤ P.sqrtX ∧ P.sqrtX^2 ≤ P.X ∧ 0 ≤ P.A ∧ 0 ≤ P.wC ∧
    0 < middleCombinedGood P ∧ rationalBadCeiling P ≤ (205/1000000)*middleCombinedGood P := by
  decide +kernel

/-- Each of the physical piece starts allows a joint constant-diagonal fraction below
`205 / 10⁶`, even with the positive symmetric merge contribution discarded. -/
theorem middle_combined_fraction (i : Fin 33) {b Tgood Tbad : ℝ} (hb : ((packetPiece i).X : ℝ) ≤ b)
    (hb0 : 0 ≤ Tbad) (hg : (middleCombinedGood (packetPiece i) : ℝ) ≤ Tgood)
    (hbad : Tbad ≤ middleCombinedBad (packetPiece i) (1/Real.sqrt b)) :
    Tbad/(Tgood+Tbad) ≤ 205/1000000 := by
  let P := packetPiece i
  let r := 1/Real.sqrt b
  let R : ℝ := 1/(P.sqrtX:ℝ)
  let k : ℝ := 1001/1000
  obtain ⟨hlo,hX,hA,hw,hg₀,hnum⟩ := combined_ceiling_check i
  have hn : 1000 ≤ (P.sqrtX:ℝ) := by exact_mod_cast hlo
  have hn2 : (P.sqrtX:ℝ)^2 ≤ b := le_trans (by exact_mod_cast hX : (P.sqrtX:ℝ)^2 ≤ (P.X:ℝ)) hb
  have hx := Real.le_sqrt_of_sq_le hn2
  have hr : r ≤ R := one_div_le_one_div_of_le (by linarith) hx
  have hR : R ≤ 1/1000 := one_div_le_one_div_of_le (by norm_num) hn
  have hr0 : 0 ≤ r := by dsimp only [r]; positivity
  have hR0 : 0 ≤ R := hr0.trans hr
  have hu : r ≤ 1/1000 := hr.trans hR
  have hr2 : r^2 ≤ (1/1000:ℝ)^2 := pow_le_pow_left₀ hr0 hu _
  have hd : 0 < 1-r^2 := by norm_num at hr2; linarith
  have ht : r/(1-r^2) ≤ k*R := by
    rw [div_eq_mul_inv,mul_comm k]
    apply mul_le_mul hr _ (inv_nonneg.mpr hd.le) hR0
    rw [← one_div,div_le_iff₀ hd]
    dsimp only [k]
    linarith
  have ht0 : 0 ≤ r/(1-r^2) := div_nonneg hr0 hd.le
  have ha' : 0 ≤ (P.A:ℝ) := by exact_mod_cast hA
  have hw' : 0 ≤ 2*(P.wC:ℝ) := mul_nonneg (by norm_num) (by exact_mod_cast hw)
  have hcompare : middleCombinedBad P r ≤ (rationalBadCeiling P : ℝ) := by
    unfold middleCombinedBad rationalBadCeiling
    push_cast
    apply add_le_add _ (mul_le_mul_of_nonneg_left ht hw')
    exact add_le_add (mul_le_mul_of_nonneg_left hr ha') (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 ht _) hw')
  have hconst : (rationalBadCeiling P : ℝ) ≤ (((205/1000000)*middleCombinedGood P : ℚ) : ℝ) :=
    Rat.cast_le.mpr hnum
  push_cast at hconst
  have hgt : (0:ℝ) < middleCombinedGood P := by exact_mod_cast hg₀
  rw [div_le_iff₀ (add_pos_of_pos_of_nonneg (hgt.trans_le hg) hb0)]
  exact ((hbad.trans hcompare).trans hconst).trans
    (mul_le_mul_of_nonneg_left (hg.trans (le_add_of_nonneg_right hb0)) (by norm_num))

/-- The combined packet clears the exact typed-mixture gate with the single global log-size
bound `570`. This uses the published selected exponent. -/
theorem middle_combined_packet_gate {X : Type*} [Fintype X] [Nonempty X] (hQ : 2 ≤ Fintype.card X)
    (hL : Real.log (Fintype.card X) ≤ 570) {good bad packet : FiniteLaw (Fin 12 → X)}
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 205/1000000)
    (hgood : blockGateUnitMixed good 11) (hbad : HasUniformMarginals bad)
    (hpacket : ∀ z, packet.weight z = (1-t)*good.weight z + t*bad.weight z) :
    blockGateUnitMixed packet blockGateR := by
  have hκ : Real.exp (-(570*(1-blockGateKappa))) < blockGateKappa := by
    rw [Real.exp_neg,← one_div,div_lt_iff₀ (Real.exp_pos _)]
    have h := Real.add_one_le_exp (570*(1-blockGateKappa))
    norm_num [blockGateKappa] at h ⊢
    linarith
  apply exact_joint_block_gate hQ hL ht0 (ht.trans (by norm_num)) ht hgood hbad hpacket hκ
  · rw [← mixtureBound_eq]
    linarith [nonroot_mixture_bound.1]
  · norm_num [blockGateTheta,blockGateKappa]

end Sarkozy.RecordInduction.Production
