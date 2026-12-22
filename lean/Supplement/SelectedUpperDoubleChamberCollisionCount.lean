module

public import Supplement.SelectedUpperDoubleChamberGeometry

/-! The natural collision estimate with the physical EL21 and FL21 degrees. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.DoubleChamber

open Finset Sarkozy.Labellings Sarkozy.Extraction Sarkozy.SpectralD

variable (c : Kind)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 20000 in
private theorem total_weight :
    ∑ i, ∑ j, collisionA (data c).halfGraph (data c).sgn i j ≤ 140000 := by
  have hc : ∑ i, ∑ j, 2^(collisionR (data c).sgn i - (if j ∈ rowsN (data c).sgn i then 1 else 0) +
      rowsMg (data c).halfGraph (data c).sgn j i) ≤ (140000:ℕ) := by cases c <;> decide +kernel
  unfold collisionA
  exact_mod_cast hc

private theorem natural_bound {p : ℕ} (hp : 2^47 ≤ p) :
    0 ≤ collisionDnat (data c).halfGraph (data c).sgn p 18 ∧ collisionDnat (data c).halfGraph (data c).sgn p 18 ≤ 150000/(p:ℝ) := by
  have h46 : 2^46 ≤ p := by omega
  have hpR : (140737488355328:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 < (p:ℝ) := by linarith
  have hL : (999/1000:ℝ)^18 ≤ collisionLint (data c).halfGraph p 18 := by
    calc _ = ∏ _i : (data c).cut.Half, (999/1000:ℝ) := by rw [prod_const,card_univ,half_card_data c]
         _ ≤ _ := prod_le_prod₀ (fun _ _ => by norm_num) fun i _ => by
           norm_num only [Nat.cast_ofNat]
           linarith [(count_error c) (by omega) i]
  have hU : collisionUps (data c).halfGraph (data c).sgn p 18 ≤ (1001/1000:ℝ)^18 := by
    have he (i : (data c).cut.Half) : coarseError (rowsDeg0 (data c).halfGraph i + collisionR (data c).sgn i) p 36 ≤ 1/1000 := by
      apply (coarseError_mono (by norm_num) ((full_degree c) i)).trans
      rw [coarseError_eq]
      norm_num only [Nat.cast_ofNat]
      have hr2 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg p)) (FE.rate h46) 2
      linarith [FE.rate h46]
    calc _ ≤ ∏ _i : (data c).cut.Half, (1001/1000:ℝ) := by
           apply prod_le_prod₀
           · intro i _
             exact add_nonneg zero_le_one (coarseError_nonneg (by positivity) _)
           · intro i _
             norm_num only [Nat.cast_ofNat, show 2*(18:ℝ)=36 by norm_num]
             linarith [he i]
         _ = _ := by rw [prod_const,card_univ,half_card_data c]
  have hL0 : 0 < collisionLint (data c).halfGraph p 18 := lt_of_lt_of_le (by norm_num) hL
  have hratio : collisionUps (data c).halfGraph (data c).sgn p 18 / collisionLint (data c).halfGraph p 18 ≤ 21/20 := by
    apply (div_le_iff₀ hL0).mpr
    norm_num at hU hL
    linarith
  let A := ∑ i, ∑ j, collisionA (data c).halfGraph (data c).sgn i j
  have ha : 0 ≤ A := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by unfold collisionA; positivity
  have hD : collisionDeltaPlus (data c).halfGraph ≤ 6 := Finset.sup_le fun i _ => (half_degree c) i
  have hs : Real.sqrt 2 ^ collisionDeltaPlus (data c).halfGraph ≤ 64 :=
    ((pow_le_pow_left₀ (Real.sqrt_nonneg _) (by norm_num : Real.sqrt 2 ≤ (2:ℝ)) _).trans
      (pow_le_pow_right₀ (by norm_num) hD)).trans (by norm_num)
  let X := collisionXi (data c).halfGraph (data c).sgn (p:ℝ)
  have hx0 : 0 ≤ X := mul_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr hp0.le)) ha
  have hx : X ≤ 8960000/(p:ℝ) := by
    calc X ≤ 64*(p:ℝ)⁻¹*140000 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hs (inv_nonneg.mpr hp0.le)) (total_weight c) ha (by positivity)
         _ = _ := by ring
  have hx1 : X ≤ 1 := hx.trans ((div_le_one hp0).mpr (by linarith))
  have hex : Real.exp X - 1 - X ≤ 1/(p:ℝ) := by
    apply (exp_remainder_le_square hx0 hx1).trans ((pow_le_pow_left₀ hx0 hx 2).trans _)
    field_simp
    linarith
  have hex0 : 0 ≤ Real.exp X - 1 - X := by linarith [Real.add_one_le_exp X]
  have hlin := mul_le_mul_of_nonneg_left (total_weight c) (inv_nonneg.mpr hp0.le)
  unfold collisionDnat
  constructor
  · apply mul_nonneg _ (add_nonneg (mul_nonneg (inv_nonneg.mpr hp0.le) ha) hex0)
    apply div_nonneg _ hL0.le
    exact prod_nonneg fun _ _ => add_nonneg zero_le_one (coarseError_nonneg (by positivity) _)
  · apply (mul_le_mul hratio (add_le_add hlin hex) (add_nonneg (mul_nonneg (inv_nonneg.mpr hp0.le) ha) hex0) (by norm_num)).trans
    field_simp
    norm_num

theorem collision_count {p : ℕ} [Fact p.Prime] (hp : 2^47 ≤ p) (hW : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) (data c).G).Nonempty) (v : EuclideanSpace ℝ ((data c).cut.Half → ZMod p)) :
    ‖Cx.collOp (data c) hne v‖ ≤ (150000/(p:ℝ))*‖v‖ := by
  let rank := fun i : (data c).cut.Half => ((data c).order.symm i).val
  have hi : Function.Injective rank := fun _ _ h => (data c).order.symm.injective (Fin.ext h)
  have hs : ∀ i, coarseError (rowsDeg0 (data c).halfGraph i) (Fintype.card (ZMod p)) 18 < 1 := by
    intro i
    rw [ZMod.card]
    exact ((count_error c) (by omega) i).trans_lt (by norm_num)
  have hb := collision_opBound_natural hW (data c).halfGraph (data c).sgn
    (fun j k => by unfold Cuts.SpecData.sgn; split_ifs <;> simp) (data c).sgn_antisymm
    ((data c).half_nonempty hne) (half_card_data c).le hs (fun _ _ => rank) (fun _ _ _ _ _ _ h => hi h)
    (fun _ => rank) (fun _ => hi)
  rw [ZMod.card] at hb
  have hb' := hb.mono ((natural_bound c) hp).1 ((natural_bound c) hp).2
  have hk : Cx.collKer (p:=p) (data c) = collisionKernelColl (data c).sgn := funext fun x => funext fun y => Cx.collKer_eq (data c) x y
  unfold Cx.collOp
  rw [hk]
  exact Cx.kernelOp_norm_le_of_opBound (data c).halfGraph ((data c).half_nonempty hne) _ (by positivity) hb' v

end Sarkozy.RecordInduction.UpperPrime.DoubleChamber
