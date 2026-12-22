module

public import Supplement.SelectedMiddleL20UniformMass

/-! Positive majorants for the protected Schur block and the 20 pinned rectangles. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features.Schur.Uniform
open Sarkozy.L20Cap Sarkozy.Cuts Sarkozy.Recentering Sarkozy.SpectralC

variable {p : ℕ} {r : ℝ} (d : PrimeRange p r)
include d

theorem PrimeRange.b : bPrice p ≤ 129*r^2 := by
  rw [bPrice,d.square,d.eta_formula]
  exact b_upper d.radius

theorem PrimeRange.margin : 9/10 ≤ leadingMargin p := by
  unfold leadingMargin aMinus
  rw [d.square,d.eta_formula]
  exact (leading_polynomial d.radius).trans (sub_le_sub_left d.b _)

theorem PrimeRange.head_cost : bPrice p^2/leadingMargin p ≤ 5*r^3 := by
  have h0 : 0≤bPrice p := by unfold bPrice eta; positivity
  rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0:ℝ)<9/10) d.margin)]
  exact (pow_le_pow_left₀ h0 d.b 2).trans ((leading_extra d.radius).trans
    ((mul_le_mul_of_nonneg_right d.margin (by positivity [d.radius.pos] : 0≤5*r^3)).trans_eq (mul_comm _ _)))

theorem PrimeRange.pin_cost : PrivatePin.privatePrice p + CorePin.corePrice p ≤ 40100*r^3 := by
  have hr := d.radius.pos
  let Z := (1-r^2)*(1-3*r^2)*(1-7*r^2)
  have hZ : 0<Z := d.z4_pos
  have hD : 0<1-r^2 := by linarith only [d.sq_small]
  have hdens : coreCubeDensity p = 16/Z := by unfold coreCubeDensity Z; simp only [div_eq_mul_inv,one_mul,d.square]
  have b : PrivatePin.delta p ≤ 155/10*r := by
    rw [PrivatePin.delta,hdens,div_eq_mul_inv (15:ℝ),d.square]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [div_le_iff₀ hD]
    rw [show 16/Z*(15*r^2)=(16*15*r^2)/Z by ring,div_le_iff₀ hZ]
    exact (private_pin d.radius).trans_eq (by ring)
  have c : CorePin.delta p ≤ 161/10*r := by
    have er : CorePin.Stars.r p=r := by
      rw [CorePin.Stars.r,d.square,Real.sqrt_sq hr.le]
    rw [CorePin.delta,CorePin.densityFactor,hdens,er,d.square]
    rw [← Real.sqrt_sq (show 0 ≤ 4*r+92*r^2 by positivity),←Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [show 16/Z/(1-r^2)*(4*r+92*r^2)^2=16*(4*r+92*r^2)^2/(Z*(1-r^2)) by field_simp,
      div_le_iff₀ (mul_pos hZ hD)]
    exact (core_pin d.radius).trans_eq (by ring)
  have hb : 0≤PrivatePin.delta p := Real.sqrt_nonneg _
  have hc : 0≤CorePin.delta p := by unfold CorePin.delta CorePin.densityFactor CorePin.Stars.r; positivity
  rw [PrivatePin.privatePrice, CorePin.corePrice,d.square]
  apply le_trans _ (pins_total d.radius)
  gcongr

variable [Fact p.Prime] [Nonempty (CoreT (ZMod p))]

theorem PrimeRange.protected (h3 : p%4=3) (ao : Target.AhlgrenOno) : alpha p ≤ 4*r^2+36*r^3 := by
  have hr := d.radius.pos
  have hD : 0<1-r^2 := by linarith only [d.sq_small]
  have hZ := d.z h3 ao
  have h0 : aZero p ≤ 4*r^2+2*r^3 := by
    rw [aZero,d.square]
    apply le_trans _ (aZero_upper d.radius)
    have he : (r^2)^2=r^4 := by ring
    rw [he]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hZ (by positivity))
  have h1 : aOne p ≤ 4*r^2+2*r^3 := by rw [aOne,d.square,d.eta_formula,show (r^2)^2=r^4 by ring]; exact aOne_upper d.radius
  have hA := max_le h0 h1
  have hf := Real.sqrt_le_iff.mpr ⟨(by norm_num : (0:ℝ)≤142/100),(div_le_iff₀ hD).mpr (field_root d.radius)⟩
  have hz' := Real.sqrt_le_iff.mpr ⟨(by norm_num : (0:ℝ)≤1001/1000),hZ.trans (by norm_num)⟩
  have hs30 : Real.sqrt 30≤548/100 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hdA0 : 0≤Features.dA p := by
    unfold Features.dA dKappa eta rp
    apply div_nonneg (by positivity) (by rw [d.square]; exact hD.le)
  unfold alpha crossPrice constantPrice
  rw [rp,d.root,d.square,d.eta_formula]
  apply le_trans _ (protected_extra d.radius)
  gcongr
  all_goals first | exact hA | exact d.dA

end Sarkozy.RecordInduction.MiddleRoot.L20.Protected.Features.Schur.Uniform
