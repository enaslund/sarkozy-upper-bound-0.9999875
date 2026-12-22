module

public import Supplement.PhysicalSelectedJointWeightedModel
public import Supplement.PhysicalSelectedJointRootDensity

/-! Common translations of weighted fold copies give positive records with
exactly uniform one-slot marginals for every positive half-chamber weight. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Production

open Finset Sarkozy.Structured Sarkozy.EnvelopeInputs Sarkozy.TheoremC Sarkozy.DensityMoments Sarkozy.DensityChain2

variable {X : Type} [Fintype X] [AddCommGroup X] (c : ReflectionCut Slot)

/-- One chamber point, copied to both halves and translated in common. -/
noncomputable def chamberOrbit (z : c.Half → X) : SlotMeasure X :=
  sampleIntegral (FiniteLaw.uniform X).weight (fun s v => c.join z z v + s)

theorem chamberOrbit_apply (z : c.Half → X) (F : (Slot → X) → ℝ) :
    chamberOrbit c z F = (FiniteLaw.uniform X).expect (fun s => F (fun v => c.join z z v + s)) := rfl

theorem chamberOrbit_prob (z : c.Half → X) : IsProbability (chamberOrbit c z) :=
  ⟨fun _ hf => (FiniteLaw.uniform X).expect_nonneg (fun _ => hf _),(FiniteLaw.uniform X).expect_const 1⟩

theorem chamberOrbit_uniform (z : c.Half → X) : HasUniformSlotMarginals (chamberOrbit c z) := by
  intro v f
  rw [(chamberOrbit_prob c z).2,one_mul,chamberOrbit_apply,←FiniteLaw.expect_uniform]
  exact DensityMoments.expect_uniform_equiv (Equiv.addLeft (c.join z z v)) f

/-- The physical diagonal for an arbitrary weighted chamber law, orbit averaged
so its one-slot marginals are multiples of uniform. -/
noncomputable def weightedChamberOrbit (μ : FiniteLaw (c.Half → X)) (w : (c.Half → X) → ℝ) : SlotMeasure X :=
  ∑ z,(μ.weight z*w z) • chamberOrbit c z

theorem eval_weightedChamberOrbit (μ : FiniteLaw (c.Half → X)) (w : (c.Half → X) → ℝ)
    (Y : SlotMeasure X →ₗ[ℝ] ℝ) :
    Y (weightedChamberOrbit c μ w) = μ.expect (fun z => w z*Y (chamberOrbit c z)) := by
  simp only [weightedChamberOrbit,map_sum,map_smul,smul_eq_mul,FiniteLaw.expect,mul_assoc]

theorem weightedChamberOrbit_apply (μ : FiniteLaw (c.Half → X)) (w : (c.Half → X) → ℝ) (F : (Slot → X) → ℝ) :
    weightedChamberOrbit c μ w F = μ.expect (fun z => w z*(FiniteLaw.uniform X).expect (fun s => F (fun v => c.join z z v+s))) := by
  simp only [weightedChamberOrbit,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,FiniteLaw.expect,chamberOrbit_apply,mul_assoc]

theorem weightedChamberOrbit_mass (μ : FiniteLaw (c.Half → X)) (w : (c.Half → X) → ℝ) :
    mass (weightedChamberOrbit c μ w) = μ.expect w := by
  simp only [mass,weightedChamberOrbit_apply,FiniteLaw.expect_const,mul_one]

theorem weightedChamberOrbit_positive (μ : FiniteLaw (c.Half → X)) {w : (c.Half → X) → ℝ} (hw : ∀ z,0≤w z) :
    IsPositiveRecord (weightedChamberOrbit c μ w) := by
  constructor
  · intro F hF
    rw [weightedChamberOrbit_apply]
    exact μ.expect_nonneg fun z => mul_nonneg (hw z) ((FiniteLaw.uniform X).expect_nonneg fun _ => hF _)
  · intro v f
    rw [weightedChamberOrbit_apply,weightedChamberOrbit_mass]
    have h (z : c.Half → X) : (FiniteLaw.uniform X).expect (fun s => f (c.join z z v+s)) = (∑ x,f x)/Fintype.card X := by
      rw [←FiniteLaw.expect_uniform]; exact DensityMoments.expect_uniform_equiv (Equiv.addLeft (c.join z z v)) f
    simp only [h,FiniteLaw.expect_mul_const]

/-- Positive orbit weights preserve the exact unnormalized mixed constant. -/
theorem weightedChamberOrbit_moment [DecidableEq X] (μ : FiniteLaw (c.Half → X)) (w : (c.Half → X) → ℝ) (hw : ∀ z,0≤w z)
    (q R : ℝ) (h : ∀ f : Slot → X → ℝ, |μ.expect (fun z => w z*∏ v,f v (c.join z z v))| ≤ R*∏ v,(FiniteLaw.uniform X).lpNorm q (f v)) :
    SelectedWeightMoment (lawDensity (weightedChamberOrbit c μ w)) q R := by
  let K := weightedChamberOrbit c μ w
  intro f
  have hρ z : 0 ≤ lawDensity K z := lawDensity_nonneg_of_isNonneg (weightedChamberOrbit_positive c μ hw).1 z
  change |∑ z,|lawDensity K z| * ∏ v,f v (z v)| ≤ _
  simp only [abs_of_nonneg (hρ _)]
  rw [←apply_eq_sum_lawDensity K (fun z => ∏ v,f v (z v)),weightedChamberOrbit_apply]
  have swap : μ.expect (fun z => w z*(FiniteLaw.uniform X).expect (fun s => ∏ v,f v (c.join z z v+s))) =
      (FiniteLaw.uniform X).expect (fun s => μ.expect (fun z => w z*∏ v,f v (c.join z z v+s))) := by
    unfold FiniteLaw.expect
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun z _ => by ring
  rw [swap]
  apply ((FiniteLaw.uniform X).abs_expect_le _).trans
  refine ((FiniteLaw.uniform X).expect_mono fun s => ?_).trans_eq ((FiniteLaw.uniform X).expect_const _)
  have he := h (fun v x => f v ((Equiv.addRight s) x))
  simp only [uniform_lpNorm_comp_equiv] at he
  exact he

end Sarkozy.RecordInduction.Production

namespace Sarkozy.RecordInduction.Production

open Finset Sarkozy.Structured Sarkozy.EnvelopeInputs Sarkozy.TheoremC Sarkozy.DensityMoments

variable {X : Type} [Fintype X] [DecidableEq X] [AddCommGroup X] (c : ReflectionCut Slot)

omit [DecidableEq X] [Fintype X] in
private theorem join_translate (z : c.Half → X) (s : X) :
    c.join (fun v => z v+s) (fun v => z v+s) = fun v => c.join z z v+s := by
  funext v
  unfold ReflectionCut.join
  split <;> rfl

theorem chamberOrbit_positive (z : c.Half → X) : c.Positive (chamberOrbit c z) := by
  let μ := (FiniteLaw.uniform X).map (fun s (v : c.Half) => z v+s)
  have he : chamberOrbit c z = c.diagonalLaw μ.weight := by
    apply LinearMap.ext; intro f
    rw [chamberOrbit_apply]
    change _ = μ.expect (fun y => f (c.join y y))
    rw [FiniteLaw.expect_map]
    apply FiniteLaw.expect_congr; intro s
    exact congrArg f (join_translate c z s).symm
  rw [he]; exact ReflectionCut.diagonalLaw_positive c μ.nonneg

omit [DecidableEq X] in
/-- A translation-invariant chamber law is the weighted sum of the common
translation orbits of its points. This holds for every physical test. -/
theorem eval_chamber_orbits (μ : FiniteLaw (c.Half → X))
    (ht : ∀ s : X,∀ f : (c.Half → X) → ℝ, μ.expect (fun z => f (fun v => z v+s)) = μ.expect f)
    (Y : SlotMeasure X →ₗ[ℝ] ℝ) :
    Y (c.diagonalLaw μ.weight) = μ.expect (fun z => Y (chamberOrbit c z)) := by
  have he : weightedChamberOrbit c μ (fun _ => 1) = c.diagonalLaw μ.weight := by
    apply LinearMap.ext; intro f
    rw [weightedChamberOrbit_apply]
    simp only [one_mul]
    change _ = μ.expect (fun y => f (c.join y y))
    calc _ = (FiniteLaw.uniform X).expect (fun s => μ.expect (fun z => f (c.join (fun v => z v+s) (fun v => z v+s)))) := by
               simp only [join_translate,FiniteLaw.expect,mul_sum]
               rw [sum_comm]; exact sum_congr rfl fun s _ => sum_congr rfl fun z _ => by ring
         _ = _ := by simp only [ht _ (fun y => f (c.join y y)),FiniteLaw.expect_const]
  rw [←he,eval_weightedChamberOrbit]; simp only [one_mul]

end Sarkozy.RecordInduction.Production
