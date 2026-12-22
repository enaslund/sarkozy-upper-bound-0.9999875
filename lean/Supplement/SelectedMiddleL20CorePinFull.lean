module

public import Supplement.SelectedMiddleL20CoreStarBound

/-! Combine the actual 17 stars and 46 nonstars of the three-by-two
rectangle, relative to the physical pinned core and distinct private pair. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.CorePin
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.L20Cap Sarkozy.SpectralC.TwoLabel

variable {p : ℕ} [Fact p.Prime] [Nonempty (PairT (ZMod p))] [Nonempty (CoreT (ZMod p))]

noncomputable def starKernel (i : Fin 4) (C : CoreT (ZMod p)) (b : PairT (ZMod p)) :=
  ∑ M∈stars,sign i M*mono M (i.removeNth C.val) b.val.1 b.val.2

noncomputable def rectangleKernel (i : Fin 4) (C : CoreT (ZMod p)) (b : PairT (ZMod p)) :=
  ∑ M,sign i M*mono M (i.removeNth C.val) b.val.1 b.val.2

omit [Nonempty (PairT (ZMod p))] [Nonempty (CoreT (ZMod p))] in
theorem rectangle_sub_one (i : Fin 4) (C : CoreT (ZMod p)) (b : PairT (ZMod p)) :
    rectangleKernel i C b-1=starKernel i C b+nonstarKernel i C b := by
  unfold rectangleKernel
  rw [mask_partition.1,sum_insert mask_partition.2.2,sum_union mask_partition.2.1]
  unfold starKernel nonstarKernel
  simp only [sign,mono,prod_empty,one_mul]; ring

theorem physical_stars (h3 : p%4=3) (h7 : 7<p) (i : Fin 4) (t : ZMod p) (f : PairT (ZMod p)→ℝ) :
    nrm (pinned h3 i t) (recOp pairLaw (starKernel i) f)^2 ≤
      coreCubeDensity p*(4*Stars.r p)^2/(1-(p:ℝ)⁻¹)*nrm pairLaw f^2 := by
  let F := fun v : ZMod p×ZMod p => liftPair f v.1 v.2
  let W := Stars.starAction i F
  let m : ℝ := 1-(p:ℝ)⁻¹
  have mpos : 0 < m := by
    have hp : (1:ℝ)<p := by exact_mod_cast (Fact.out (p:=p.Prime)).one_lt
    exact sub_pos.mpr ((inv_lt_one₀ (by linarith)).mpr hp)
  have eq (C : CoreT (ZMod p)) : W (i.removeNth C.val)=m*recOp pairLaw (starKernel i) f C := by
    dsimp only [W,Stars.starAction,F]
    simp_rw [lift_action]
    unfold recOp starKernel
    simp_rw [sum_mul]
    rw [Sarkozy.Peyre.expect_sum _ stars (fun M b => sign i M*mono M (i.removeNth C.val) b.val.1 b.val.2*f b),mul_sum]
    apply sum_congr rfl; intro M _
    simp_rw [mul_assoc,FiniteLaw.expect_const_mul]; dsimp only [m]; ring
  have h := pow_le_pow_left₀ (nrm_nonneg _ _) (Stars.cube_bound h3 i F) 2
  rw [mul_pow,nrm_sq_expect,show nrm ((fieldLaw p).product (fieldLaw p)) F^2=_ from lift_energy f] at h
  have H := pinned_comparison h3 h7 i t (fun x => W x^2) (fun x => sq_nonneg (W x))
  rw [show (pinned h3 i t).expect (fun C => W (i.removeNth C.val)^2)=
      m^2*nrm (pinned h3 i t) (recOp pairLaw (starKernel i) f)^2 from by
    simp_rw [eq,mul_pow]; rw [FiniteLaw.expect_const_mul,nrm_sq_expect]] at H
  have hall := H.trans (mul_le_mul_of_nonneg_left h (coreCubeDensity_pos h7).le)
  change m^2* _ ≤ coreCubeDensity p*((4*Stars.r p)^2*(m*nrm pairLaw f^2)) at hall
  change _≤coreCubeDensity p*(4*Stars.r p)^2/m*nrm pairLaw f^2
  rw [div_mul_eq_mul_div,le_div_iff₀ mpos]
  apply le_of_mul_le_mul_left _ mpos
  nlinarith only [hall]

noncomputable def densityFactor (p : ℕ) := Real.sqrt (coreCubeDensity p/(1-(p:ℝ)⁻¹))
noncomputable def delta (p : ℕ) := densityFactor p*(4*Stars.r p+92*(p:ℝ)⁻¹)

/-- The manuscript's full δ_c price on each physical pinned 3-by-2
rectangle. Its three terms are the constant (removed), 4r stars and
92q nonstars, followed by the exact density factors. -/
theorem physical (h3 : p%4=3) (h7 : 7<p) (four : Target.FourCycle) (i : Fin 4) (t : ZMod p)
    (f : PairT (ZMod p)→ℝ) :
    nrm (pinned h3 i t) (recOp pairLaw (fun C b => rectangleKernel i C b-1) f) ≤ delta p*nrm pairLaw f := by
  let α := pinned h3 i t
  let d := densityFactor p
  have dp : 0≤d := Real.sqrt_nonneg _
  have hp : (1:ℝ)<p := by exact_mod_cast (Fact.out (p:=p.Prime)).one_lt
  have hm : 0<1-(p:ℝ)⁻¹ := sub_pos.mpr ((inv_lt_one₀ (by linarith)).mpr hp)
  have ds : d^2=coreCubeDensity p/(1-(p:ℝ)⁻¹) := Real.sq_sqrt (div_nonneg (coreCubeDensity_pos h7).le hm.le)
  have norm_of {K : CoreT (ZMod p)→PairT (ZMod p)→ℝ} {c : ℝ} (hc : 0≤c)
      (h : nrm α (recOp pairLaw K f)^2 ≤ coreCubeDensity p*c^2/(1-(p:ℝ)⁻¹)*nrm pairLaw f^2) :
      nrm α (recOp pairLaw K f)≤d*c*nrm pairLaw f := by
    apply nrm_le_of_sq_le _ _ (mul_nonneg dp hc)
    rw [mul_pow,ds]; exact h.trans_eq (by ring)
  have hS := norm_of (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (physical_stars h3 h7 i t f)
  have hN := norm_of (by positivity : 0≤92*(p:ℝ)⁻¹) (physical_nonstars h3 h7 four i t f)
  have he (C : CoreT (ZMod p)) : recOp pairLaw (fun C b => rectangleKernel i C b-1) f C=
      recOp pairLaw (starKernel i) f C+recOp pairLaw (nonstarKernel i) f C := by
    unfold recOp; simp_rw [rectangle_sub_one,add_mul,FiniteLaw.expect_add]
  rw [funext he]
  exact (nrm_add_le α _ _).trans ((add_le_add hS hN).trans_eq (by dsimp only [delta,d,Stars.r]; ring))

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.CorePin
