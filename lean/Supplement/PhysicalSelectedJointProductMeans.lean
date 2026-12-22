module

public import Supplement.PhysicalSelectedJointProductMoments
public import Sarkozy.PaperFrame.StepInvariance

/-! The product orbit is evaluated against the original, unmodified outside
reference. Coordinatewise translation invariance identifies its true mean
with the physical energy of the aligned diagonal. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PaperFrame Sarkozy.Functional
  Sarkozy.DensityChain Sarkozy.DensityChain2 Sarkozy.Comparison Sarkozy.Structured
  Sarkozy.FourierArithmetic Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityFibre
  Sarkozy.TheoremC Sarkozy.BracketEnergy Sarkozy.IndexSupport Sarkozy.RecordInduction.BlockClosing
  Sarkozy.RecordInduction.Production Sarkozy.DensityUpgrade Sarkozy.DensityMoments Sarkozy.OpsVariance

set_option synthInstance.maxSize 1024
attribute [local instance] orbitAtomGroup

private theorem join_diagonal {X : Type} (c : ReflectionCut Slot) (y : c.Half → X) :
    c.join y y = fun v => y (halfIndex c v) := by
  funext v; unfold ReflectionCut.join halfIndex;split <;> rfl

private theorem signed_diagonal {X : Type} [Fintype X] [DecidableEq X] (c : ReflectionCut Slot)
    (μ : FiniteLaw (c.Half → X)) : c.diagonalLaw μ.weight=signedIntegral (diagLaw c μ).weight := by
  apply LinearMap.ext;intro f
  change μ.expect (fun x => f (c.join x x))=(diagLaw c μ).expect f
  rw [diagLaw,FiniteLaw.expect_map]
  exact μ.expect_congr fun x => congrArg f (join_diagonal c x)

/-- Copying the same chamber at every selected coordinate commutes with
taking their independent product. -/
theorem aligned_diagonal_tensor {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)] (c : ReflectionCut Slot) (μ : ∀ i,FiniteLaw (c.Half → X i)) :
    c.diagonalLaw (FiniteLaw.tensor μ).weight=tensorLaw (fun i => c.diagonalLaw (μ i).weight) := by
  rw [signed_diagonal]
  simp only [signed_diagonal]
  exact signedIntegral_emit_tensor μ (halfIndex c)

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "D" => productionData H
local notation "blocks" => paperAtomMap blockMap
local notation "Fₗ" => blockLift paperM0 blocks paperTail

/-- The part of the integer-set energy evaluated outside the selected sites,
as a linear functional of an arbitrary joint measure on those sites. -/
noncomputable def outsideEnergy (L : ℕ) (B : Finset ℤ) (E : Finset (ScaleAtom L)) :
    SlotMeasure (FoldSelectedLabel L E) →ₗ[ℝ] ℝ :=
  let O := FiniteLaw.tensor (fun a : {a : ScaleAtom L // a∉E} => blockRefLaw blocks paperTail (productionData H).R.μ₀ (productionData H).R.μp L a.val)
  let f (r : Slot → FoldSelectedLabel L E) :=
    multilinearIntegral (signedIntegral O.weight) (fun v s => (Fₗ L B) (joinLabels E (r v) s))
  { toFun := fun K => K f
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem outsideEnergy_tensor (L : ℕ) (B : Finset ℤ) (E : Finset (ScaleAtom L))
    (K : ∀ a,TheoremCBlock.AtomMeasure paperM0 blocks paperTail L a)
    (hoff : ∀ a∉E,K a=(productionData H).R.law paperTail L a) :
    outsideEnergy H L B E (tensorLaw (fun i : {a : ScaleAtom L // a∈E} => K i.val))=
      diagonalIntegral (tensorLaw K) (Fₗ L B) := by
  let O := FiniteLaw.tensor (fun a : {a : ScaleAtom L // a∉E} => blockRefLaw blocks paperTail (productionData H).R.μ₀ (productionData H).R.μp L a.val)
  let f (r : Slot → FoldSelectedLabel L E) :=
    multilinearIntegral (signedIntegral O.weight) (fun v s => (Fₗ L B) (joinLabels E (r v) s))
  have hO (w) : O.weight w=∏ i : {a : ScaleAtom L // a∉E},lawDensity (K i.val) (fun v => w v i) := by
    rw [show O.weight w = _ from Structured.tensor_weight _ w]
    refine prod_congr rfl fun i _ => ?_
    rw [hoff i.val i.property]
    change _=lawDensity (blockRefLaws paperM0 blocks paperTail (productionData H).R.μ₀ (productionData H).R.μp L i.val) _
    rw [blockRefLaws_eq,Structured.lawDensity_signedIntegral_eq]
  rw [diagonalIntegral_tensorLaw_eq_structuredEnergy E K O hO (FiniteLaw.uniform Unit) (Fₗ L B)]
  simp only [structuredEnergy,FiniteLaw.expect_const]
  change (tensorLaw (fun i : {a : ScaleAtom L // a∈E} => K i.val)) f = ∑ r,selectedWeight E K r*f r
  rw [apply_eq_sum_lawDensity]
  simp only [DensityDC.lawDensity_tensorLaw,selectedWeight]

/-- Expecting the actual product orbit under any coordinatewise invariant
chamber rows gives their aligned diagonal energy with the fixed outside. -/
theorem physical_orbit_product_mean (L : ℕ) (B : Finset ℤ) (E : Finset (ScaleAtom L)) (c : ReflectionCut Slot)
    (μ : ∀ i : {a // a∈E},FiniteLaw (c.Half → BlockLabel paperM0 blocks paperTail L i.val))
    (hμ : ∀ i (s : BlockLabel paperM0 blocks paperTail L i.val) (f : (c.Half → BlockLabel paperM0 blocks paperTail L i.val) → ℝ),
      (μ i).expect (fun z => f (fun v => z v+s))=(μ i).expect f) :
    outsideEnergy H L B E (tensorLaw (fun i => c.diagonalLaw (μ i).weight)) =
      (FiniteLaw.tensor μ).expect (foldOrbitProduct H L B E c) := by
  let ν := FiniteLaw.tensor μ
  have ht (s : FoldSelectedLabel L E) (f : (c.Half → FoldSelectedLabel L E) → ℝ) :
      ν.expect (fun z => f (fun v => z v+s))=ν.expect f :=
    PaperFrame.tensor_map_invariant μ (fun i => Equiv.addRight (s i)) (fun i F => hμ i _ F) f
  rw [←aligned_diagonal_tensor,eval_chamber_orbits c ν ht]
  apply ν.expect_congr;intro z
  rw [chamberOrbit_tensor]
  let K := orbitsAt H L E c z
  have hk : (fun i : {a : ScaleAtom L // a∈E} => K i.val)=(fun i => chamberOrbit c (fun t => z t i)) := by
    funext i
    exact dite_eq_left i.property
  rw [←hk]
  exact outsideEnergy_tensor H L B E K fun a ha => dite_eq_right ha

end Sarkozy.RecordInduction.Selected.Repair
