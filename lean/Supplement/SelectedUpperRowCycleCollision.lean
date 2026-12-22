module

public import Supplement.SelectedUpperRowCycle

/-! The pinned Schur test at the degree-two, six-edge crossing graph. -/
@[expose] public section

open scoped BigOperators
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.RowFoldE

open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows
  Sarkozy.ExtractionK Sarkozy.Labellings

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem small_count (hp : 10^14 ≤ p) {z : ℕ} (hz : z ≤ 3) :
    ePin p 3 z 0 ≤ 9 * (√(p:ℝ))⁻¹^2 ∧ ePin p 3 z 0 ≤ 1/10000 ∧
    ePin p 3 z 2 ≤ 1/10000 := by
  have hr := inv_sqrt_le hp
  have hr2 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg (p:ℝ))) hr 2
  have hz' : (z:ℝ) ≤ 3 := by exact_mod_cast hz
  have h0 : (6+(z:ℝ))*(√(p:ℝ))⁻¹^2 ≤ 9 * (√(p:ℝ))⁻¹^2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  unfold ePin
  norm_num only [Nat.cast_ofNat,zero_pow,one_mul,zero_div,zero_mul,add_zero,pow_zero,Nat.cast_zero]
  exact ⟨by linarith,by linarith,by linarith⟩

private theorem neighbours : pinNX sign = pinNY sign := by decide +kernel

private theorem geometry : (∀ i, ((pinNY sign) i).card = 2) ∧
    (∑ j : Fin 3, ∑ i : Fin 3, (2:ℕ)^((pinNY sign j).card - if i∈pinNY sign j then 1 else 0)) = 24 := by
  decide +kernel

omit [Fact p.Prime] in
theorem schur_collision_price (hp : 10^14 ≤ p) {z : ℕ} (hz : z ≤ 3) :
    pinD p z 0 (pinNY sign) ≤ 25 * (√(p:ℝ))⁻¹^2 := by
  let r := (√(p:ℝ))⁻¹
  have hr : r ≤ 1/10000000 := inv_sqrt_le hp
  have hr2 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg (p:ℝ))) hr 2
  have he := small_count hp hz
  have hU : pinU p 0 (pinNY sign) = 24 * r^2 := by
    unfold pinU
    simp only [zero_add]
    have hc : (∑ j : Fin 3, ∑ i : Fin 3, (2:ℝ)^((pinNY sign j).card - if i∈pinNY sign j then 1 else 0)) = 24 := by
      exact_mod_cast geometry.2
    rw [hc,mul_comm]
  have hUps : pinUps p z 0 (pinNY sign) ≤ (1+1/10000:ℝ)^3 := by
    simp only [pinUps,geometry.1,zero_add,prod_const,card_univ,Fintype.card_fin]
    apply pow_le_pow_left₀ _ (by linarith [he.2.2]) 3
    unfold ePin
    positivity
  have hden : (1-1/10000:ℝ)^3 ≤ (1-ePin p 3 z 0)^3 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [he.2.1]) 3
  have hratio : pinUps p z 0 (pinNY sign) / (1-ePin p 3 z 0)^3 ≤ 1001/1000 := by
    rw [div_le_iff₀ (by linarith : (0:ℝ)<(1-ePin p 3 z 0)^3)]
    linarith
  have hex := SpectralD.exp_remainder_le_square (x:=24*r^2) (by positivity) (by linarith)
  have hrem : Real.exp (24*r^2)-1 ≤ (241/10)*r^2 := by
    nlinarith only [hex,mul_le_mul_of_nonneg_right (show 24^2*r^2 ≤ (1/10:ℝ) by linarith) (sq_nonneg r)]
  have hpos : 0 ≤ Real.exp (24*r^2)-1 :=
    sub_nonneg.mpr (Real.one_le_exp (by positivity))
  unfold pinD
  rw [hU]
  exact (mul_le_mul hratio hrem hpos (by norm_num)).trans
    (by nlinarith only [sq_nonneg r])

theorem collision (hp : 10^14 ≤ p) (W : WeilBound (ZMod p)) (M : Finset (ZMod p))
    (hM : M.card ≤ 3) (μ : FiniteLaw (Fin 3 → ZMod p))
    (hμ : ∀ x, μ.weight x = if x ∈ triples M then ((triples M).card:ℝ)⁻¹ else 0) :
    FormBound μ (pinKer sign) (25 * (√(p:ℝ))⁻¹^2) := by
  have he : ePin p 3 M.card 0 < 1 := (small_count hp hM).2.1.trans_lt (by norm_num)
  have h := pinned_collision_opBound W M (noPins p) (fun _ _ => Or.inl rfl)
    (fun _ _ h => False.elim (h rfl)) 0 (fun i => (pin_count i).le)
    (by simpa only [ZMod.card] using he) sign signs
  simp only [ZMod.card,neighbours,Real.sqrt_mul_self (pinD_nonneg _ _ _ _ he)] at h
  exact Blocks.FormBound.mono (Coll.formBound_of_opBound μ (triples M) hμ _
    (pinD_nonneg _ _ _ _ he) h) (schur_collision_price hp hM)

end Sarkozy.RecordInduction.UpperPrime.JointRows.RowFoldE
