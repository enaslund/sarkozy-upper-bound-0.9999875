module

public import Supplement.PhysicalSelectedJointCoupledModels
public import Supplement.PhysicalSelectedJointCoupledOrbit

/-! The second moment of a jointly sampled folded energy with the true
reference at all unselected sites. The two copies use one common fold cut. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PaperFrame Sarkozy.Functional
  Sarkozy.DensityChain Sarkozy.DensityChain2 Sarkozy.Comparison Sarkozy.Structured
  Sarkozy.FourierArithmetic Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityFibre
  Sarkozy.TheoremC Sarkozy.BracketEnergy Sarkozy.IndexSupport Sarkozy.RecordInduction.BlockClosing
  Sarkozy.RecordInduction.Production Sarkozy.DensityUpgrade Sarkozy.DensityMoments Sarkozy.OpsVariance

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "D" => productionData H
local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP
local notation "Fₗ" => blockLift paperM0 blocks paperTail

/-- Translation on each selected alphabet is addition in its actual CRT block. -/
@[instance_reducible] noncomputable def orbitAtomGroup (L : ℕ) : ∀ a : ScaleAtom L,AddCommGroup (BlockLabel paperM0 blocks paperTail L a)
  | .inl _ => inferInstance
  | .inr _ => inferInstance

attribute [local instance] orbitAtomGroup

set_option synthInstance.maxSize 1024

open Classical

abbrev FoldSelectedLabel (L : ℕ) (E : Finset (ScaleAtom L)) :=
  (a : {a // a∈E}) → BlockLabel paperM0 blocks paperTail L a.val

/-- A joint chamber point is translated in each chosen factor. Every
unselected factor uses its original physical reference. -/
noncomputable def orbitsAt (L : ℕ) (E : Finset (ScaleAtom L)) (c : ReflectionCut Slot)
    (z : c.Half → FoldSelectedLabel L E) (a : ScaleAtom L) : TheoremCBlock.AtomMeasure paperM0 blocks paperTail L a :=
  if ha : a∈E then chamberOrbit c (fun t => z t ⟨a,ha⟩) else (productionData H).R.law paperTail L a

noncomputable def foldOrbitProduct (L : ℕ) (B : Finset ℤ) (E : Finset (ScaleAtom L)) (c : ReflectionCut Slot)
    (z : c.Half → FoldSelectedLabel L E) : ℝ :=
  diagonalIntegral (tensorLaw (orbitsAt H L E c z)) (Fₗ L B)

theorem foldOrbitProduct_nonneg (L : ℕ) (B : Finset ℤ) (E : Finset (ScaleAtom L)) (c : ReflectionCut Slot)
    (hc : IsFamilyCut c) (z : c.Half → FoldSelectedLabel L E) : 0 ≤ foldOrbitProduct H L B E c z := by
  apply (ReflectionCut.Positive.tensor (c:=c) (L:=orbitsAt H L E c z) ?_).diagonal_nonneg
  intro a
  by_cases ha : a∈E
  · rw [orbitsAt,dite_eq_left ha]
    exact chamberOrbit_positive c _
  · rw [orbitsAt,dite_eq_right ha]
    exact (productionData H).law_positive hc L a

private theorem orbitDensity (L : ℕ) (E : Finset (ScaleAtom L)) (c : ReflectionCut Slot)
    (z : c.Half → FoldSelectedLabel L E) (r : Slot → FoldSelectedLabel L E) :
    selectedWeight E (orbitsAt H L E c z) r=lawDensity (chamberOrbit c z) r := by
  rw [chamberOrbit_product_density (I := {a // a∈E}) (X := fun b => BlockLabel paperM0 blocks paperTail L b.val) c z r]
  unfold selectedWeight
  exact prod_congr rfl fun i _ => by rw [orbitsAt,dite_eq_left i.property]

private theorem l2_self_test {S m A e : ℝ} (hS : 0 ≤ S) (hA : 0≤A) (he : 0≤e) (hm : m≤√S)
    (h : S ≤ √S*A + m*e) : √S ≤ A+e := by
  rcases (Real.sqrt_nonneg S).eq_or_lt with hr|hr
  · rw [←hr]; exact add_nonneg hA he
  · apply le_of_mul_le_mul_left _ hr
    rw [←sq,Real.sq_sqrt hS,mul_add]
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hm he))

/-- The full joint, self-tested second moment of the folded integer-set
energy, uniform over the selected sets and the half laws of unit mixed L³⁰. -/
theorem physical_fold_product_L2 :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (E : Finset (ScaleAtom L)) (cut : ReflectionCut Slot)
      (μ : ∀ i : {a // a∈E},FiniteLaw (cut.Half → BlockLabel paperM0 blocks paperTail L i.val)),
      E.Nonempty → IsFamilyCut cut → (∀ i,MixedLpBound (diagLaw cut (μ i)) 30 1) →
      (∏ b,((if b∈E then atomQ blocks paperTail paperPP paperEP L b else 1 : ℕ):ℝ)) ≤ ((blockScale*L:ℕ):ℝ)^stageTau →
      let η := foldOrbitProduct H L B E cut
      √((FiniteLaw.tensor (J:={a : ScaleAtom L // a∈E}) (V:=cut.Half)
        (X:=fun b => BlockLabel paperM0 blocks paperTail L b.val) μ).expect (fun z => η z^2)) ≤
        (1+scaleU blockScale M₀ Qc stageTau L)*(productionData H).Y L B*((stepR (mods L) E 1:ℕ):ℝ)^decay +
        c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B) := by
  classical
  obtain ⟨c,hc,ht⟩ := physical_weighted_family H
  refine ⟨c,hc,?_⟩
  filter_upwards [ht] with L hL
  intro C hC hi B hB hY E cut μ hE hcut hm hsmall η
  let ν := FiniteLaw.tensor (J:={a : ScaleAtom L // a∈E}) (V:=cut.Half)
    (X:=fun b => BlockLabel paperM0 blocks paperTail L b.val) μ
  let S := ν.expect (fun z => η z^2)
  let d := c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B
  let Pr := (1+scaleU blockScale M₀ Qc stageTau L)*(productionData H).Y L B*((stepR (mods L) E 1:ℕ):ℝ)^decay
  have hη (z) : 0≤η z := foldOrbitProduct_nonneg H L B E cut hcut z
  have hp (z) (a) (ha : a∈E) : IsPositiveRecord (orbitsAt H L E cut z a) ∧ mass (orbitsAt H L E cut z a)=1 := by
    rw [orbitsAt,dite_eq_left ha]
    exact ⟨⟨(chamberOrbit_prob cut _).1,chamberOrbit_uniform cut _⟩,(chamberOrbit_prob cut _).2⟩
  have hoff (z) (a) (ha : a∉E) : orbitsAt H L E cut z a=(productionData H).R.law paperTail L a := dite_eq_right ha
  have heq (r : Slot → FoldSelectedLabel L E) : ν.expect (fun z => η z*selectedWeight E (orbitsAt H L E cut z) r)=
      lawDensity (weightedChamberOrbit cut ν η) r := by
    simp only [orbitDensity]
    unfold lawDensity
    rw [weightedChamberOrbit_apply]
    rfl
  have hmix : SelectedWeightMoment (fun r => ν.expect fun z => η z*selectedWeight E (orbitsAt H L E cut z) r)
      (72/params.densityExponent) (√S) := by
    rw [funext heq]
    exact weighted_orbit_tensor_moment cut μ hm η hη
  have hh := hL C hC hi B hB hY E _ ν η (orbitsAt H L E cut) (√S) hE hη (Real.sqrt_nonneg _) hp hoff hmix hsmall
  have hsq : ν.expect (fun z => η z*diagonalIntegral (tensorLaw (orbitsAt H L E cut z)) (Fₗ L B))=S :=
    ν.expect_congr fun z => (sq (η z)).symm
  rw [hsq] at hh
  have hP : 0≤Pr := mul_nonneg (mul_nonneg (by linarith only [scaleU_nonneg blockScale M₀ Qc stageTau L] :
    0≤1+scaleU blockScale M₀ Qc stageTau L) (Param.counterexample_pos params hC hY).le) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hd : 0≤d := mul_nonneg (mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ _)
  exact l2_self_test (ν.expect_nonneg fun _ => sq_nonneg _) hP hd (Real.le_sqrt_of_sq_le (ν.mean_sq_le_second_moment η)) hh

end Sarkozy.RecordInduction.Selected.Repair
