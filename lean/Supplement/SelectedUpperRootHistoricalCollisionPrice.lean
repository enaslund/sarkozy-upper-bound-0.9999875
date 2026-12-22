module

public import Supplement.SelectedUpperRootHistoricalCollisionOrder

/-! Price the ordered 36-site coincidence bound for the entire high grid.
The chart profile is checked once for both signs of the self-adjoint form. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.Coincidence.Ordered

open Finset Sarkozy.Extraction Sarkozy.SpectralD Sarkozy.Labellings

private def factor (t : ℕ) : ℚ :=
  1 + 2^t*(((t:ℚ)/2-1+(2:ℚ)⁻¹^t)*(2^26:ℚ)⁻¹+72*((2^26:ℚ)⁻¹)^2)

private theorem factor_ge (t : ℕ) {p : ℕ} (hp : 2^52 ≤ p) :
    1+coarseError t (p:ℝ) 72 ≤ (factor t:ℝ) := by
  apply (add_le_add_right (collision_coarseError_anti t (by norm_num) (show (0:ℝ)<2^52 by positivity) (by exact_mod_cast hp)) 1).trans_eq
  unfold coarseError coarseH factor
  rw [show (2:ℝ)^52=(2^26)^2 by norm_num,Real.sqrt_sq (by positivity)]
  push_cast
  ring

private theorem prod_bound (c : Cut) {p : ℕ} (hp : 2^52 ≤ p) (i j : Site c) :
    ∏ v ∈ univ.erase i, (1+coarseError (collisionT (physical c).halfGraph (physical c).sgn
      (fun _ _ => rank c) i j v) p 72) ≤ (9/4:ℝ)*(9999/10000:ℝ)^36 := by
  let F (v : Site c) := (factor (profileAt c ((chart c).symm v)):ℝ)
  have h1 (v : Site c) : 1 ≤ F v := (le_add_of_nonneg_right (coarseError_nonneg (q:=(p:ℝ)) (by norm_num : (0:ℝ)≤72) _)).trans (factor_ge _ hp)
  calc _ ≤ ∏ v ∈ univ.erase i,F v := prod_le_prod₀ (fun _ _ => add_nonneg zero_le_one (coarseError_nonneg (by positivity) _)) fun v hv =>
          (add_le_add_right (coarseError_mono (by norm_num) (site_bound c i j (mem_erase.mp hv).1)) 1).trans (factor_ge _ hp)
       _ ≤ ∏ v,F v := prod_le_prod_of_subset_of_one_le₀ (subset_univ _) (fun v _ => zero_le_one.trans (h1 v)) (fun v _ _ => h1 v)
       _ = ∏ k : Fin 36, (factor (profileAt c k):ℝ) := by
          rw [←(chart c).prod_comp F]
          simp only [F,Equiv.symm_apply_apply]
       _ ≤ _ := by
          have hq : ∏ k : Fin 36,factor (profileAt c k) ≤ (9/4)*(9999/10000:ℚ)^36 := by cases c <;> decide +kernel
          have h := (Rat.cast_le (K:=ℝ)).mpr hq
          push_cast at h
          exact h

variable (c : Cut) {p : ℕ} (hp : 2^52 ≤ p)

include hp in
private theorem error10 : coarseError 10 (p:ℝ) 36 ≤ 1/10000 := by
  apply (collision_coarseError_anti 10 (by norm_num) (show (0:ℝ)<2^52 by positivity) (by exact_mod_cast hp)).trans
  unfold coarseError
  rw [show (2:ℝ)^52=(2^26)^2 by norm_num,Real.sqrt_sq (by positivity)]
  norm_num [coarseH]

include hp in
private theorem denominator : (9999/10000:ℝ)^36 ≤ collisionLint (physical c).halfGraph p 36 := by
  calc _ = ∏ _i : Site c,(9999/10000:ℝ) := by rw [prod_const,card_univ,nsites]
       _ ≤ _ := prod_le_prod₀ (fun _ _ => by norm_num) fun i _ => by
         have he := (coarseError_mono (by norm_num) (internal_degree c i)).trans (error10 hp)
         dsimp
         linarith

include hp in
private theorem single : collisionD1 (physical c).halfGraph (physical c).sgn
    (fun _ _ => rank c) p 36 ≤ 135000000/(p:ℝ) := by
  let D := physical c
  let A := collisionA D.halfGraph D.sgn
  let L := collisionLint D.halfGraph p 36
  have hL := denominator c hp
  have h0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (show 0<p by omega)
  unfold collisionD1
  rw [←div_eq_inv_mul,div_le_div_iff₀ (mul_pos hp0 h0) hp0]
  have h := calc
    ∑ i,∑ j, A i j * ∏ v ∈ univ.erase i, (1+coarseError (collisionT D.halfGraph D.sgn (fun _ _ => rank c) i j v) p 72)
        ≤ ∑ i,∑ j,A i j *((9/4:ℝ)*(9999/10000:ℝ)^36) :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (prod_bound c hp i j) (by unfold A collisionA; positivity)
    _ = (∑ i,∑ j,A i j)*((9/4:ℝ)*(9999/10000:ℝ)^36) := by simp only [sum_mul]
    _ ≤ 60000000*((9/4:ℝ)*(9999/10000:ℝ)^36) := mul_le_mul_of_nonneg_right (weight_sum c) (by positivity)
    _ ≤ 135000000*L := by linarith only [hL]
  norm_num only [Nat.cast_ofNat,show 2*(36:ℝ)=72 by norm_num]
  have heq : (135000000*L)*(p:ℝ)=135000000*((p:ℝ)*L) := by ring
  exact (mul_le_mul_of_nonneg_right h hp0.le).trans_eq heq

include hp in
private theorem count_ratio :
    collisionUps (physical c).halfGraph (physical c).sgn (p:ℝ) 36 /
        collisionLint (physical c).halfGraph (p:ℝ) 36 ≤ 130 := by
  have hfull (i : Site c) : rowsDeg0 (physical c).halfGraph i+collisionR (physical c).sgn i ≤ 20 := by
    rw [rowsDeg0_eq_full_nbrCount]
    cases c with
    | chamber =>
      exact (show ∀ u : Root.LL20.cut.Half,nbrCount Root.LL20.halfGraph (univ.erase u) u+(Root.LL20.Nset u).card ≤ 20 from
        by simp only [Root.nbrCount_eq Root.LL20 Root.LL20_G,Root.Nset_card_eq Root.LL20 Root.LL20_G]; decide +kernel) i
    | layer =>
      exact Nat.add_le_add (Root.LL22_d0_le i) (Root.LL22_r_le i)
  have h20 : coarseError 20 (p:ℝ) 72 ≤ 1/7 := by
    apply (collision_coarseError_anti 20 (by norm_num) (show (0:ℝ)<2^52 by positivity) (by exact_mod_cast hp)).trans
    unfold coarseError
    rw [show (2:ℝ)^52=(2^26)^2 by norm_num,Real.sqrt_sq (by positivity)]
    norm_num [coarseH]
  have hL := denominator c hp
  have hU : collisionUps (physical c).halfGraph (physical c).sgn p 36 ≤ (8/7:ℝ)^36 := by
    calc _ ≤ ∏ _i : Site c,(8/7:ℝ) := by
           apply prod_le_prod₀
           · intro i _
             exact add_nonneg zero_le_one (coarseError_nonneg (by positivity) _)
           · intro i _
             have he := (coarseError_mono (by norm_num) (hfull i)).trans h20
             norm_num only [Nat.cast_ofNat,show 2*(36:ℝ)=72 by norm_num]
             linarith
         _ = _ := by rw [prod_const,card_univ,nsites]
  apply (div_le_iff₀ (lt_of_lt_of_le (by positivity) hL)).mpr
  have h : (8/7:ℝ)^36 ≤ 130*(9999/10000:ℝ)^36 := by norm_num
  linarith only [h, hU,hL]

include hp in
private theorem tail : let G := (physical c).halfGraph; let σ := (physical c).sgn
    0 ≤ collisionUps G σ p 36 / collisionLint G p 36 * (Real.exp (collisionXi G σ p)-1-collisionXi G σ p) ∧
      collisionUps G σ p 36 / collisionLint G p 36 * (Real.exp (collisionXi G σ p)-1-collisionXi G σ p) ≤ 106600/(p:ℝ) := by
  have hpR : (4503599627370496:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 < (p:ℝ) := by linarith
  let G := (physical c).halfGraph
  let σ := (physical c).sgn
  let A := ∑ i,∑ j,collisionA G σ i j
  let X := collisionXi G σ (p:ℝ)
  have ha : 0 ≤ A := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by unfold collisionA; positivity
  have hd : collisionDeltaPlus G ≤ 10 := Finset.sup_le fun i _ => internal_degree c i
  have hroot : Real.sqrt 2^collisionDeltaPlus G ≤ 32 := (pow_le_pow_right₀ (by norm_num) hd).trans_eq
    (by rw [show 10=2*5 by rfl,pow_mul,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]; norm_num)
  have hX0 : 0 ≤ X := mul_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr hp0.le)) ha
  have hX : X ≤ 1920000000/(p:ℝ) := by
    calc X ≤ 32*(p:ℝ)⁻¹*60000000 := mul_le_mul (mul_le_mul_of_nonneg_right hroot (inv_nonneg.mpr hp0.le)) (weight_sum c) ha (by positivity)
         _ = _ := by ring
  have hX1 : X ≤ 1 := hX.trans ((div_le_one hp0).mpr (by linarith))
  have hex : Real.exp X-1-X ≤ 820/(p:ℝ) := by
    apply (exp_remainder_le_square hX0 hX1).trans ((pow_le_pow_left₀ hX0 hX 2).trans _)
    field_simp
    linarith
  have hex0 : 0 ≤ Real.exp X-1-X := by linarith only [Real.add_one_le_exp X]
  have hL0 : 0 < collisionLint G p 36 := lt_of_lt_of_le (by positivity) (denominator c hp)
  refine ⟨mul_nonneg (div_nonneg (prod_nonneg fun _ _ => add_nonneg zero_le_one (coarseError_nonneg (by positivity) _)) hL0.le) hex0,?_⟩
  exact (mul_le_mul (count_ratio c hp) hex hex0 (by norm_num)).trans_eq (by ring)

include hp in
theorem operator [Fact p.Prime] (hw : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) (physical c).G).Nonempty) (v : EuclideanSpace ℝ (Site c → ZMod p)) :
    ‖Cx.collOp (physical c) hne v‖ ≤ (136000000/(p:ℝ))*‖v‖ := by
  let D := physical c
  have hs : ∀ i,coarseError (rowsDeg0 D.halfGraph i) (Fintype.card (ZMod p)) 36 < 1 := by
    intro i
    rw [ZMod.card]
    exact ((coarseError_mono (by norm_num) (internal_degree c i)).trans (error10 hp)).trans_lt (by norm_num)
  have hb := collision_opBound_ord hw D.halfGraph D.sgn
    (fun j k => by unfold Cuts.SpecData.sgn; split_ifs <;> simp) D.sgn_antisymm
    (D.half_nonempty hne) (nsites c).le hs (fun _ _ => rank c) (fun _ _ _ _ _ _ h => rank_injective c h)
    (fun _ => rank c) (fun _ => rank_injective c)
  rw [ZMod.card] at hb
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (show 0<p by omega)
  have hA : 0 ≤ collisionD1 D.halfGraph D.sgn (fun _ _ => rank c) p 36 := by
    apply collisionD1_nonneg _ _ _ hp0
    simpa only [ZMod.card,Nat.cast_ofNat] using hs
  have ht := tail c hp
  have h0 : 0 ≤ collisionDord D.halfGraph D.sgn (fun _ _ => rank c) p 36 := by
    unfold collisionDord
    exact add_nonneg hA ht.1
  have h1 : collisionDord D.halfGraph D.sgn (fun _ _ => rank c) p 36 ≤ 136000000/(p:ℝ) := by
    unfold collisionDord
    exact (add_le_add (single c hp) ht.2).trans (by rw [←add_div]; exact div_le_div_of_nonneg_right (by norm_num) hp0.le)
  have hk : Cx.collKer (p:=p) D=collisionKernelColl D.sgn := by funext x y; exact Cx.collKer_eq D x y
  change ‖Cx.collOp D hne v‖ ≤ _
  unfold Cx.collOp
  rw [hk]
  exact Cx.kernelOp_norm_le_of_opBound D.halfGraph (D.half_nonempty hne) _ (by positivity) (hb.mono h0 h1) v

end Sarkozy.RecordInduction.UpperPrime.RootFrame.Coincidence.Ordered
