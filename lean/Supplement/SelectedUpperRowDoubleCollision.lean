module

public import Supplement.SelectedUpperRowDoubleFactors

/-! The pinned Schur test at the degree-four, 24-edge crossing graph. -/
@[expose] public section

open scoped BigOperators
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.DoubleE

open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows
  Sarkozy.ExtractionK Sarkozy.Labellings

variable {p : ℕ} [Fact p.Prime]

private theorem geometry : (∀ i, ((pinNY sign) i).card = 4) ∧
    (∑ j : Fin 6, ∑ i : Fin 6, (2:ℕ)^((pinNY sign j).card - if i∈pinNY sign j then 1 else 0)) = 384 := by
  decide +kernel

omit [Fact p.Prime] in
theorem schur_collision_price (hp : 10^14 ≤ p) {z : ℕ} (hz : z ≤ 6) :
    pinD p z 0 (pinNY sign) ≤ 390 * (√(p:ℝ))⁻¹^2 := by
  let r := (√(p:ℝ))⁻¹
  have hr : r ≤ 1/10000000 := RowFoldE.inv_sqrt_le hp
  have hr2 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg (p:ℝ))) hr 2
  have he0 := Classes.tiny hp hz (show 0≤4 by decide)
  have he4 := Classes.tiny hp hz (show 4≤4 by decide)
  have hU : pinU p 0 (pinNY sign) = 384 * r^2 := by
    unfold pinU
    simp only [zero_add]
    have hc : (∑ j : Fin 6, ∑ i : Fin 6, (2:ℝ)^((pinNY sign j).card - if i∈pinNY sign j then 1 else 0)) = 384 := by
      exact_mod_cast geometry.2
    rw [hc,mul_comm]
  have hUps : pinUps p z 0 (pinNY sign) ≤ (1+1/100000:ℝ)^6 := by
    simp only [pinUps,geometry.1,zero_add,prod_const,card_univ,Fintype.card_fin]
    apply pow_le_pow_left₀ _ (by linarith [he4]) 6
    unfold ePin
    positivity
  have hden : (1-1/100000:ℝ)^6 ≤ (1-ePin p 6 z 0)^6 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [he0]) 6
  have hratio : pinUps p z 0 (pinNY sign) / (1-ePin p 6 z 0)^6 ≤ 1001/1000 := by
    rw [div_le_iff₀ (by linarith : (0:ℝ)<(1-ePin p 6 z 0)^6)]
    linarith
  have hex := SpectralD.exp_remainder_le_square (x:=384*r^2) (by positivity) (by linarith)
  have hrem : Real.exp (384*r^2)-1 ≤ 385*r^2 := by
    nlinarith only [hex,mul_le_mul_of_nonneg_right (show 384^2*r^2 ≤ (1:ℝ) by linarith) (sq_nonneg r)]
  have hpos : 0 ≤ Real.exp (384*r^2)-1 :=
    sub_nonneg.mpr (Real.one_le_exp (by positivity))
  unfold pinD
  rw [hU]
  exact (mul_le_mul hratio hrem hpos (by norm_num)).trans
    (by nlinarith only [sq_nonneg r])

theorem collision (hp : 10^14 ≤ p) (W : WeilBound (ZMod p)) (M : Finset (ZMod p))
    (hM : M.card ≤ 6) (μ : FiniteLaw (Fin 6 → ZMod p))
    (hμ : ∀ x, μ.weight x = if x ∈ tuples M then ((tuples M).card:ℝ)⁻¹ else 0) :
    FormBound μ (pinKer sign) (390 * (√(p:ℝ))⁻¹^2) := by
  have he : ePin p 6 M.card 0 < 1 := (Classes.tiny hp hM (show 0≤4 by decide)).trans_lt (by norm_num)
  have h := pinned_collision_opBound W M (zeroPins p) (fun _ _ => Or.inl rfl)
    (fun _ _ h => False.elim (h rfl)) 0 (fun i => (pin_count i).le)
    (by simpa only [ZMod.card] using he) sign signs
  simp only [ZMod.card,Classes.transposed,Real.sqrt_mul_self (pinD_nonneg _ _ _ _ he)] at h
  exact Blocks.FormBound.mono (Coll.formBound_of_opBound μ (tuples M) hμ _
    (pinD_nonneg _ _ _ _ he) h) (schur_collision_price hp hM)

end Sarkozy.RecordInduction.UpperPrime.JointRows.DoubleE
