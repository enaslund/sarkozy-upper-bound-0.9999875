module

public import Supplement.PhysicalSelectedJointFoldOrbit
public import Supplement.PhysicalSelectedJointUniformVariance

/-! A joint orbit across arbitrarily many aligned fold coordinates. The
translation law factors across blocks, while the energy-dependent chamber
weight is allowed to couple all the chosen coordinates. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Production

open Finset Sarkozy.DensityMoments Sarkozy.Structured Sarkozy.EnvelopeInputs Sarkozy.TheoremC
  Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle Sarkozy.OpsVariance Sarkozy.Variance

variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
  [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)] [∀ i,AddCommGroup (X i)]
  (c : ReflectionCut Slot)

omit [Fintype I] [DecidableEq I] [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)] [∀ i,AddCommGroup (X i)] in
private theorem join_pi (z : c.Half → ∀ i,X i) (v : Slot) (i : I) :
    c.join z z v i = c.join (fun t => z t i) (fun t => z t i) v := by
  unfold ReflectionCut.join
  split <;> rfl

/-- The orbit on the product alphabet is exactly the independent tensor
of the uniformly translated factor orbits, at every fixed chamber point. -/
theorem chamberOrbit_tensor (z : c.Half → ∀ i,X i) :
    chamberOrbit c z = tensorLaw (fun i => chamberOrbit c (fun t => z t i)) := by
  let ν (i : I) := (FiniteLaw.uniform (X i)).map (fun s v => c.join (fun t => z t i) (fun t => z t i) v+s)
  have he (i : I) : chamberOrbit c (fun t => z t i)=signedIntegral (ν i).weight := by
    apply LinearMap.ext
    intro F
    rw [chamberOrbit_apply,←FiniteLaw.expect_eq_signedIntegral,FiniteLaw.expect_map];rfl
  rw [show (fun i => chamberOrbit c (fun t => z t i))=(fun i => signedIntegral (ν i).weight) from funext he,
    ←FiniteLaw.signedIntegral_tensor]
  apply LinearMap.ext
  intro F
  rw [chamberOrbit_apply,←FiniteLaw.expect_eq_signedIntegral,expect_tensor_map,pi_uniform]
  apply FiniteLaw.expect_congr;intro s
  exact congrArg F (funext fun v => funext fun i => congrArg (· + s i) (join_pi c z v i))

/-- Density of the full orbit on a given physical slot pattern. -/
theorem chamberOrbit_product_density (z : c.Half → ∀ i,X i) (w : Slot → ∀ i,X i) :
    lawDensity (chamberOrbit c z) w = ∏ i,lawDensity (chamberOrbit c (fun t => z t i)) (fun v => w v i) := by
  rw [chamberOrbit_tensor]
  exact DensityDC.lawDensity_tensorLaw _ _

/-- The diagonal mixed moment tensors across aligned copies. -/
theorem diagonal_mixed_tensor (μ : ∀ i,FiniteLaw (c.Half → X i)) {q : ℝ} (hq : 0<q)
    (h : ∀ i,MixedLpBound (diagLaw c (μ i)) q 1) : MixedLpBound (diagLaw c (FiniteLaw.tensor μ)) q 1 := by
  have he : diagLaw c (FiniteLaw.tensor μ) = FiniteLaw.tensor (fun i => diagLaw c (μ i)) := by
    apply DensityMoments.law_eq_of_expect
    intro F
    simp only [diagLaw]
    rw [FiniteLaw.expect_map,expect_tensor_eq_pi,expect_tensor_map]
    rfl
  rw [he]
  simpa only [prod_const_one] using MixedLpBound.tensor (fun i => diagLaw c (μ i)) hq (fun _ => 1) (fun _ => zero_le_one) h

/-- A single L² price controls an arbitrary nonnegative, jointly sampled
weight multiplying the aligned orbit. -/
theorem weighted_orbit_tensor_moment (μ : ∀ i,FiniteLaw (c.Half → X i))
    (h : ∀ i,MixedLpBound (diagLaw c (μ i)) 30 1) (w : (c.Half → ∀ i,X i) → ℝ) (hw : ∀ z,0≤w z) :
    SelectedWeightMoment (lawDensity (weightedChamberOrbit c (FiniteLaw.tensor μ) w))
      (72/params.densityExponent) (√((FiniteLaw.tensor μ).expect (fun z => w z^2))) := by
  apply weightedChamberOrbit_moment c _ w hw
  intro f
  apply (StrongFold.weighted_chamber c _ (by norm_num : (0:ℝ)<30) (diagonal_mixed_tensor c μ (by norm_num) h) w f).trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply prod_le_prod₀ (fun v _ => (FiniteLaw.uniform _).lpNorm_nonneg _ _)
  exact fun v _ => (FiniteLaw.uniform _).lpNorm_mono (by norm_num) (by norm_num [params]) (f v)

end Sarkozy.RecordInduction.Production
