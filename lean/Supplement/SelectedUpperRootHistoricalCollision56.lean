module

public import Supplement.SelectedUpperRootCoincidenceWeight

/-! A uniform collision price from 2^56, using the original physical signed
graphs, their weighted merge counts, and the quadratic exponential tail. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.Coincidence.Earlier

open Finset Sarkozy.Extraction Sarkozy.SpectralD Sarkozy.Labellings

variable (c : Cut) {p : ℕ} (hp : 2^56 ≤ p)

include hp in
private theorem error10 : coarseError 10 (p:ℝ) 36 ≤ 1/10000 := by
  apply (collision_coarseError_anti 10 (by norm_num) (show (0:ℝ)<2^56 by positivity) (by exact_mod_cast hp)).trans
  unfold coarseError
  rw [show (2:ℝ)^56=(2^28)^2 by norm_num,Real.sqrt_sq (by positivity)]
  norm_num [coarseH]

include hp in
private theorem count_ratio :
    collisionUps (physical c).halfGraph (physical c).sgn (p:ℝ) 36 /
        collisionLint (physical c).halfGraph (p:ℝ) 36 ≤ 4 := by
  have hfull (i : Site c) : rowsDeg0 (physical c).halfGraph i+collisionR (physical c).sgn i ≤ 20 := by
    rw [rowsDeg0_eq_full_nbrCount]
    cases c with
    | chamber =>
      exact (show ∀ u : Root.LL20.cut.Half,nbrCount Root.LL20.halfGraph (univ.erase u) u+(Root.LL20.Nset u).card ≤ 20 from
        by simp only [Root.nbrCount_eq Root.LL20 Root.LL20_G,Root.Nset_card_eq Root.LL20 Root.LL20_G]; decide +kernel) i
    | layer =>
      exact Nat.add_le_add (Root.LL22_d0_le i) (Root.LL22_r_le i)
  have h20 : coarseError 20 (p:ℝ) 72 ≤ 1/28 := by
    apply (collision_coarseError_anti 20 (by norm_num) (show (0:ℝ)<2^56 by positivity) (by exact_mod_cast hp)).trans
    unfold coarseError
    rw [show (2:ℝ)^56=(2^28)^2 by norm_num,Real.sqrt_sq (by positivity)]
    norm_num [coarseH]
  have hL : (9999/10000:ℝ)^36 ≤ collisionLint (physical c).halfGraph p 36 := by
    calc _ = ∏ _i : Site c,(9999/10000:ℝ) := by rw [prod_const,card_univ,nsites]
         _ ≤ _ := prod_le_prod₀ (fun _ _ => by norm_num) fun i _ => by
           have he := (coarseError_mono (by norm_num) (internal_degree c i)).trans (error10 hp)
           dsimp
           linarith
  have hU : collisionUps (physical c).halfGraph (physical c).sgn p 36 ≤ (29/28:ℝ)^36 := by
    calc _ ≤ ∏ _i : Site c,(29/28:ℝ) := by
           apply prod_le_prod₀
           · intro i _
             exact add_nonneg zero_le_one (coarseError_nonneg (by positivity) _)
           · intro i _
             have he := (coarseError_mono (by norm_num) (hfull i)).trans h20
             norm_num only [Nat.cast_ofNat,show 2*(36:ℝ)=72 by norm_num]
             linarith
         _ = _ := by rw [prod_const,card_univ,nsites]
  apply (div_le_iff₀ (lt_of_lt_of_le (by positivity) hL)).mpr
  have h : (29/28:ℝ)^36 ≤ 4*(9999/10000:ℝ)^36 := by norm_num
  linarith only [h, hU,hL]

include hp in
private theorem natural_bound :
    0 ≤ collisionDnat (physical c).halfGraph (physical c).sgn (p:ℝ) 36 ∧
    collisionDnat (physical c).halfGraph (physical c).sgn (p:ℝ) 36 ≤ 240000208/(p:ℝ) := by
  have hpR : (72057594037927936:ℝ) ≤ p := by exact_mod_cast hp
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
  have hex : Real.exp X-1-X ≤ 52/(p:ℝ) := by
    apply (exp_remainder_le_square hX0 hX1).trans ((pow_le_pow_left₀ hX0 hX 2).trans _)
    field_simp
    linarith
  have hex0 : 0 ≤ Real.exp X-1-X := by linarith only [Real.add_one_le_exp X]
  have hlin := mul_le_mul_of_nonneg_left (weight_sum c) (inv_nonneg.mpr hp0.le)
  have hL0 : 0 < collisionLint G p 36 := Finset.prod_pos fun i _ => by
    have he := (coarseError_mono (by norm_num) (internal_degree c i)).trans (error10 hp)
    dsimp
    linarith
  unfold collisionDnat
  constructor
  · apply mul_nonneg _ (add_nonneg (mul_nonneg (inv_nonneg.mpr hp0.le) ha) hex0)
    exact div_nonneg (prod_nonneg fun _ _ => add_nonneg zero_le_one (coarseError_nonneg (by positivity) _)) hL0.le
  · apply (mul_le_mul (count_ratio c hp) (add_le_add hlin hex)
      (add_nonneg (mul_nonneg (inv_nonneg.mpr hp0.le) ha) hex0) (by norm_num)).trans
    ring_nf
    rfl

include hp in
theorem operator [Fact p.Prime] (hw : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) (physical c).G).Nonempty) (v : EuclideanSpace ℝ (Site c → ZMod p)) :
    ‖Cx.collOp (physical c) hne v‖ ≤ (240000208/(p:ℝ))*‖v‖ := by
  let D := physical c
  let rank := fun i : Site c => (D.order.symm i).val
  have hi : Function.Injective rank := fun _ _ h => D.order.symm.injective (Fin.ext h)
  have hs : ∀ i,coarseError (rowsDeg0 D.halfGraph i) (Fintype.card (ZMod p)) 36 < 1 := by
    intro i
    rw [ZMod.card]
    exact ((coarseError_mono (by norm_num) (internal_degree c i)).trans (error10 hp)).trans_lt (by norm_num)
  have hb := collision_opBound_natural hw D.halfGraph D.sgn
    (fun j k => by unfold Cuts.SpecData.sgn; split_ifs <;> simp) D.sgn_antisymm
    (D.half_nonempty hne) (nsites c).le hs (fun _ _ => rank) (fun _ _ _ _ _ _ h => hi h)
    (fun _ => rank) (fun _ => hi)
  rw [ZMod.card] at hb
  obtain ⟨h0,h1⟩ := natural_bound c hp
  have hk : Cx.collKer (p:=p) D=collisionKernelColl D.sgn := by funext x y; exact Cx.collKer_eq D x y
  change ‖Cx.collOp D hne v‖ ≤ _
  unfold Cx.collOp
  rw [hk]
  exact Cx.kernelOp_norm_le_of_opBound D.halfGraph (D.half_nonempty hne) _ (by positivity) (hb.mono h0 h1) v

end Sarkozy.RecordInduction.UpperPrime.RootFrame.Coincidence.Earlier
