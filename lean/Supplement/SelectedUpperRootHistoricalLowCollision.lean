module

public import Supplement.SelectedUpperRootHistoricalLowFactors

/-! Sharp single pins and the ordered multiple-collision strata on the actual
36-site law. The rate parameter can be set at any original low band. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.Coincidence.Ordered.Low

open Finset Sarkozy.Extraction Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.Labellings

variable (c : Cut) {p : ℕ} (q : ℚ) (hq : rp p ≤ (q:ℝ))
  (hd : err q 10 36 < 1) (hp : 2^47 ≤ p)

def coefficientWith (c : Cut) (q U : ℚ) : ℚ :=
  ((Signed.signedMass c)*U+profileProduct c q 1*1920000000^2*q^2+2*fullProduct q*1920000000^3*q^4)/den q

include hq hd hp in
theorem single_with (U : ℚ) (cap : ∀ i j : Site c,
    ∏ v ∈ univ.erase i,(1+coarseError (collisionT (physical c).halfGraph (physical c).sgn (fun _ _ => rank c) i j v) p 72) ≤ (U:ℝ)) :
    let D := physical c
    let B := collisionD1Sharp D.halfGraph D.sgn (fun _ _ => rank c) p 36
    0 ≤ B ∧ B ≤ (Signed.signedMass c:ℝ)*(U:ℝ) / ((p:ℝ)*(den q:ℝ)) := by
  let D := physical c
  let L := collisionLint D.halfGraph p 36
  let A := collisionAtilde D.halfGraph D.sgn
  have hp0 : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  obtain ⟨hden,hL⟩ := lint c q hq hd
  have hL0 : 0<L := hden.trans_le hL
  have ht := calc
    ∑ i,∑ j,A i j* ∏ v ∈ univ.erase i,(1+coarseError (collisionT D.halfGraph D.sgn (fun _ _ => rank c) i j v) p 72)
      ≤ ∑ i, ∑ j,A i j*(U:ℝ) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (cap i j) (collisionAtilde_nonneg ..)
    _ = (∑ i,∑ j,A i j)*(U:ℝ) := by simp only [sum_mul]
    _ = (Signed.signedMass c:ℝ)*(U:ℝ) := by rw [Signed.weight_sum c]
  dsimp only
  unfold collisionD1Sharp
  norm_num only [Nat.cast_ofNat,show 2*(36:ℝ)=72 by norm_num]
  rw [←div_eq_inv_mul]
  have hsum0 : 0≤∑ i,∑ j,A i j*∏ v ∈ univ.erase i,(1+coarseError (collisionT D.halfGraph D.sgn (fun _ _ => rank c) i j v) p 72) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (collisionAtilde_nonneg ..)
      (prod_nonneg fun _ _ => add_nonneg zero_le_one (coarseError_nonneg (by positivity) _))
  exact ⟨div_nonneg hsum0 (mul_pos hp0 hL0).le,div_le_div₀ (hsum0.trans ht) ht (mul_pos hp0 hden) (mul_le_mul_of_nonneg_left hL hp0.le)⟩

include hq hd hp in
theorem single_bound :
    let D := physical c
    let B := collisionD1Sharp D.halfGraph D.sgn (fun _ _ => rank c) p 36
    0 ≤ B ∧ B ≤ (Signed.signedMass c:ℝ)*(profileProduct c q 0:ℝ) / ((p:ℝ)*(den q:ℝ)) := by
  let D := physical c
  have cap (i j : Site c) := profile_product_bound c q hq 0 (collisionT D.halfGraph D.sgn (fun _ _ => rank c) i j)
    (univ.erase i) (fun v hv => le_min ((collisionT_le _ _ _ (mem_erase.mp hv).1).trans (degree20 c v))
      (by simpa only [Nat.add_zero] using site_bound c i j (mem_erase.mp hv).1))
  exact single_with c q hq hd hp _ cap

include hp in
private theorem xi :
    let X := collisionXi (physical c).halfGraph (physical c).sgn (p:ℝ)
    0 ≤ X ∧ X ≤ 1/36 ∧ X ≤ 1920000000*(rp p)^2 := by
  let G := (physical c).halfGraph
  let σ := (physical c).sgn
  let A := ∑ i,∑ j,collisionA G σ i j
  let X := collisionXi G σ (p:ℝ)
  have hpR : (140737488355328:ℝ)≤p := by exact_mod_cast hp
  have hp0 : 0<(p:ℝ) := by linarith
  have ha : 0≤A := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by unfold collisionA; positivity
  have hdg : collisionDeltaPlus G ≤ 10 := Finset.sup_le fun i _ => internal_degree c i
  have hroot : Real.sqrt 2^collisionDeltaPlus G ≤ 32 := (pow_le_pow_right₀ (by norm_num) hdg).trans_eq
    (by rw [show 10=2*5 by rfl,pow_mul,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]; norm_num)
  have hX : X ≤ 1920000000/(p:ℝ) := by
    calc X ≤ 32*(p:ℝ)⁻¹*60000000 := mul_le_mul (mul_le_mul_of_nonneg_right hroot (inv_nonneg.mpr hp0.le)) (weight_sum c) ha (by positivity)
         _ = _ := by ring
  refine ⟨mul_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr hp0.le)) ha,hX.trans ((div_le_iff₀ hp0).mpr (by linarith)),?_⟩
  rw [rp_sq,←div_eq_mul_inv]
  exact hX

include hq hd hp in
theorem multiple_bound :
    let D := physical c
    collisionD2 D.halfGraph D.sgn (fun _ => rank c) p 36 ≤
      ((profileProduct c q 1:ℝ)*1920000000^2*(q:ℝ)^2+2*(fullProduct q:ℝ)*1920000000^3*(q:ℝ)^4) /
      ((p:ℝ)*(den q:ℝ)) := by
  let D := physical c
  let G := D.halfGraph
  let σ := D.sgn
  let X := collisionXi G σ p
  let f := collisionUpsK G σ (fun _ => rank c) p 36
  have hX := xi c hp
  have hf (k : ℕ) : 0≤f k := prod_nonneg fun _ _ => add_nonneg zero_le_one (coarseError_nonneg (by positivity) _)
  have hV := product_nonneg c q hq 1
  have hW := full_nonneg q
  have hr : 0≤rp p := by unfold rp; positivity
  have h2 : X^2≤1920000000^2*(q:ℝ)^2*(p:ℝ)⁻¹ := by
    calc X^2 ≤ (1920000000*(rp p)^2)^2 := pow_le_pow_left₀ hX.1 hX.2.2 _
         _ = 1920000000^2*(rp p)^2*(p:ℝ)⁻¹ := by rw [←rp_sq]; ring
         _ ≤ _ := by gcongr
  have h3 : X^3≤1920000000^3*(q:ℝ)^4*(p:ℝ)⁻¹ := by
    calc X^3 ≤ (1920000000*(rp p)^2)^3 := pow_le_pow_left₀ hX.1 hX.2.2 _
         _ = 1920000000^3*(rp p)^4*(p:ℝ)⁻¹ := by rw [←rp_sq]; ring
         _ ≤ _ := by gcongr
  have ht := (finite_tail hX.1 hX.2.1 hW f hf (two_upper c q hq) (fun k _ => all_upper c q hq k)).trans
    (add_le_add (mul_le_mul_of_nonneg_left h2 hV) (mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num) hW)))
  obtain ⟨hden,hL⟩ := lint c q hq hd
  have hp0 : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  dsimp only
  unfold collisionD2
  rw [nsites,←div_eq_inv_mul]
  have hfinal := div_le_div₀ (show 0≤_ by have := hr.trans hq; positivity) ht hden hL
  apply hfinal.trans_eq
  ring

include hq hd hp in
theorem operator_with (U : ℚ) (cap : ∀ i j : Site c,
    ∏ v ∈ univ.erase i,(1+coarseError (collisionT (physical c).halfGraph (physical c).sgn (fun _ _ => rank c) i j v) p 72) ≤ (U:ℝ))
    [Fact p.Prime] (hp3 : p%4=3) (hw : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) (physical c).G).Nonempty) (v : EuclideanSpace ℝ (Site c → ZMod p)) :
    ‖Cx.collOp (physical c) hne v‖ ≤ ((coefficientWith c q U:ℝ)/p)*‖v‖ := by
  let D := physical c
  have hp0 : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have h1 := (Rat.cast_lt (K:=ℝ)).mpr hd
  push_cast at h1
  have he (v : Site c) : coarseError (rowsDeg0 D.halfGraph v) (p:ℝ) 36 < 1 :=
    ((coarseError_mono (by norm_num) (internal_degree c v)).trans (err_bound q hq 10 36)).trans_lt h1
  have heF : ∀ v : Site c,coarseError (rowsDeg0 D.halfGraph v) (Fintype.card (ZMod p)) 36 < 1 := by
    simpa only [ZMod.card] using he
  have hσ (j k : Site c) : D.sgn j k=0 ∨ D.sgn j k=1 ∨ D.sgn j k= -1 := by unfold Cuts.SpecData.sgn; split_ifs <;> simp
  have hm : quadraticChar (ZMod p) (-1) = -1 := by
    have hp2 : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
    exact (quadraticChar_neg_one hp2).trans (by rw [ZMod.card,ZMod.χ₄_nat_three_mod_four hp3])
  have hs := collision_opBound_signed hw D.halfGraph D.sgn hσ D.sgn_antisymm hm
    (D.half_nonempty hne) (nsites c).le heF (fun _ _ => rank c) (fun _ _ _ _ _ _ h => rank_injective c h)
  have ht := collision_opBound2 hw D.halfGraph D.sgn hσ D.sgn_antisymm
    (D.half_nonempty hne) (nsites c).le heF (fun _ => rank c) (fun _ => rank_injective c)
  rw [ZMod.card] at hs ht
  have hS := single_with c q hq hd hp U cap
  have hT := multiple_bound c q hq hd hp
  have hT0 := collisionD2_nonneg D.halfGraph D.sgn (fun _ => rank c) hp0 he
  have hb := Sarkozy.Influence.OpBound.add hs ht hS.1 hT0
  have h1 := (add_le_add hS.2 hT).trans_eq (show _=(coefficientWith c q U:ℝ)/(p:ℝ) by
    unfold coefficientWith
    push_cast
    ring)
  have h0 := add_nonneg hS.1 hT0
  have hk : Cx.collKer (p:=p) D=collisionKernelColl D.sgn := by funext x y; exact Cx.collKer_eq D x y
  change ‖Cx.collOp D hne v‖ ≤ _
  unfold Cx.collOp
  rw [hk]
  apply Cx.kernelOp_norm_le_of_opBound D.halfGraph (D.half_nonempty hne) _ (h0.trans h1) _ v
  simp only [collisionKernelColl_eq,add_div]
  exact hb.mono h0 h1

include hq hd hp in
theorem operator [Fact p.Prime] (hp3 : p%4=3) (hw : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) (physical c).G).Nonempty) (v : EuclideanSpace ℝ (Site c → ZMod p)) :
    ‖Cx.collOp (physical c) hne v‖ ≤ ((coeff c q:ℝ)/p)*‖v‖ := by
  let D := physical c
  have cap (i j : Site c) := profile_product_bound c q hq 0 (collisionT D.halfGraph D.sgn (fun _ _ => rank c) i j)
    (univ.erase i) (fun v hv => le_min ((collisionT_le _ _ _ (mem_erase.mp hv).1).trans (degree20 c v))
      (by simpa only [Nat.add_zero] using site_bound c i j (mem_erase.mp hv).1))
  exact operator_with c q hq hd hp _ cap hp3 hw hne v

end Sarkozy.RecordInduction.UpperPrime.RootFrame.Coincidence.Ordered.Low
