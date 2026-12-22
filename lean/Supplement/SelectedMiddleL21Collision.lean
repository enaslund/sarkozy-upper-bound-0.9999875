module

public import Supplement.SelectedMiddleL21Scalars
public import Sarkozy.SpectralD.CollisionOperators

/-! The full natural collision correction on the physical L21 middle cut. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L21
open Finset Sarkozy.MiddlePrimeInputs Sarkozy.Extraction Sarkozy.Labellings

theorem collision_sum : ∑ i,∑ j,collisionA cut.halfGraph cut.sgn i j = 216 := by
  have h : (∑ i : Half,∑ j : Half,(2:ℕ)^(collisionR cut.sgn i -
      (if j ∈ rowsN cut.sgn i then 1 else 0) + rowsMg cut.halfGraph cut.sgn j i)) = 216 := by decide +kernel
  unfold collisionA
  exact_mod_cast h

theorem collision_price {p : ℕ} (hp : 2^24 ≤ p) :
    0 ≤ collisionDnat cut.halfGraph cut.sgn p 6 ∧ collisionDnat cut.halfGraph cut.sgn p 6 ≤ 240/p := by
  let q : ℝ := p
  let r := (Real.sqrt q)⁻¹
  have hq : (16777216:ℝ) ≤ q := by dsimp [q]; exact_mod_cast hp
  have hq0 : 0 < q := by linarith only [hq]
  have hr : r ≤ 1/4096 := by
    rw [one_div]; exact inv_anti₀ (show (0:ℝ)<4096 by norm_num)
      ((Real.le_sqrt (by norm_num) hq0.le).mpr (by linarith only [hq]))
  have hr2 : r^2 ≤ 1/16777216 := by
    dsimp only [r]; rw [inv_pow,Real.sq_sqrt hq0.le,one_div]
    exact inv_anti₀ (by norm_num) hq
  have h2 : coarseError 2 q 6 ≤ 1/4000 := by
    change 2^2*(coarseH 2*r+6*r^2) ≤ _
    norm_num only [coarseH,Nat.cast_ofNat] at *
    linarith only [hr,hr2]
  have h4 : coarseError 4 q 12 ≤ 1/200 := by
    change 2^4*(coarseH 4*r+12*r^2) ≤ _
    norm_num only [coarseH,Nat.cast_ofNat] at *
    linarith only [hr,hr2]
  have hd : ∀ j : Half, rowsDeg0 cut.halfGraph j = 2 := by decide +kernel
  have hdeg : ∀ j : Half, rowsDeg0 cut.halfGraph j + collisionR cut.sgn j = 4 := by decide +kernel
  have hc : Fintype.card Half = 6 := by decide +kernel
  have hL : (1-1/4000:ℝ)^6 ≤ collisionLint cut.halfGraph q 6 := by
    unfold collisionLint
    rw [← hc,← card_univ,← prod_const]
    exact prod_le_prod₀ (fun _ _ => by norm_num) fun j _ => by rw [hd,card_univ,hc]; exact sub_le_sub_left h2 _
  have hU : collisionUps cut.halfGraph cut.sgn q 6 ≤ (1+1/200:ℝ)^6 := by
    unfold collisionUps
    rw [← hc,← card_univ,← prod_const]
    exact prod_le_prod₀ (fun j _ => add_nonneg zero_le_one (coarseError_nonneg (by positivity) _))
      fun j _ => by rw [hdeg,card_univ,hc]; norm_num only [Nat.cast_ofNat,show (2:ℝ)*6=12 by norm_num]; linarith only [h4]
  have hU0 : 0 ≤ collisionUps cut.halfGraph cut.sgn q 6 := prod_nonneg fun _ _ =>
    add_nonneg zero_le_one (coarseError_nonneg (by positivity) _)
  have hL0 : 0 < collisionLint cut.halfGraph q 6 := lt_of_lt_of_le (by norm_num) hL
  have ratio : collisionUps cut.halfGraph cut.sgn q 6 / collisionLint cut.halfGraph q 6 ≤ 11/10 := by
    rw [div_le_iff₀ hL0]; linarith only [hU,hL]
  have hx : collisionXi cut.halfGraph cut.sgn q = 432/q := by
    unfold collisionXi
    rw [collision_sum,show collisionDeltaPlus cut.halfGraph = 2 by decide +kernel,Real.sq_sqrt (by norm_num)]
    ring
  let x := 432/q
  have hx1 : 0 < 1-x := by dsimp only [x]; rw [sub_pos,div_lt_one hq0]; linarith
  have hle : Real.exp x * (1-x) ≤ 1 := calc
    _ ≤ Real.exp x * Real.exp (-x) := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-x)]) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp
  have hprice : Real.exp x - 1 - x ≤ 1/q := by
    apply le_of_mul_le_mul_right _ hx1
    have hs : x^2 ≤ (1/q)*(1-x) := by
      dsimp only [x]
      field_simp
      nlinarith only [hq]
    nlinarith only [hle,hs]
  unfold collisionDnat
  change 0 ≤ _ / _ * (q⁻¹*_+(Real.exp (collisionXi cut.halfGraph cut.sgn q)-1-collisionXi cut.halfGraph cut.sgn q)) ∧
    _ / _ * (q⁻¹*_+(Real.exp (collisionXi cut.halfGraph cut.sgn q)-1-collisionXi cut.halfGraph cut.sgn q)) ≤ 240/q
  rw [collision_sum,hx]
  change 0 ≤ _ / _ * (q⁻¹*216+(Real.exp x-1-x)) ∧ _ / _ * (q⁻¹*216+(Real.exp x-1-x)) ≤ 240/q
  have hterm : 0 ≤ q⁻¹*216+(Real.exp x-1-x) := by linarith only [Real.add_one_le_exp x,inv_pos.mpr hq0]
  refine ⟨mul_nonneg (div_nonneg hU0 hL0.le) hterm,?_⟩
  calc _ ≤ (11/10)*(q⁻¹*216+1/q) := mul_le_mul ratio (add_le_add_right hprice _) hterm (by norm_num)
       _ = ((11/10)*217)/q := by ring
       _ ≤ 240/q := div_le_div_of_nonneg_right (by norm_num) hq0.le

theorem physical_collision {p : ℕ} [Fact p.Prime] (hp : 2^24 ≤ p) (w : WeilBound (ZMod p))
    (hne : (injLabellings (ZMod p) cut.G).Nonempty) (u : EuclideanSpace ℝ (Half → ZMod p)) :
    ‖SpectralD.Cx.collOp cut hne u‖ ≤ (240/(p:ℝ))*‖u‖ := by
  let rank : Half → ℕ := fun i => ((ordMid .l21).symm i).val
  have hi : Function.Injective rank := fun _ _ h => (ordMid .l21).symm.injective (Fin.ext h)
  have hc : Fintype.card Half = 6 := by decide +kernel
  have hs : ∀ j, coarseError (rowsDeg0 cut.halfGraph j) (Fintype.card (ZMod p)) 6 < 1 :=
    fun j => (hehat_mid (p:=p) .l21 j).trans_lt (hehat1_mid .l21 hp)
  have h := collision_opBound_natural w cut.halfGraph cut.sgn (by decide +kernel) cut.sgn_antisymm
    (cut.half_nonempty hne) hc.le hs (fun _ _ => rank) (fun _ _ _ _ _ _ h => hi h) (fun _ => rank) (fun _ => hi)
  rw [ZMod.card] at h
  have hb := h.mono (collision_price hp).1 (collision_price hp).2
  unfold SpectralD.Cx.collOp
  rw [show SpectralD.Cx.collKer (p:=p) cut = collisionKernelColl cut.sgn from funext fun x => funext fun y => SpectralD.Cx.collKer_eq cut x y]
  exact SpectralD.Cx.kernelOp_norm_le_of_opBound cut.halfGraph (cut.half_nonempty hne) _ (by positivity) hb u

end Sarkozy.RecordInduction.MiddleRoot.L21
