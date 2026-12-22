module

public import Sarkozy.DensityChain.LargeTerms
public import Sarkozy.EnvelopeEnergiesPaper.MiddleMoments
public import Sarkozy.EnvelopeInputs.FoldedLaws
public import Sarkozy.EnvelopeInputs.LabelBound
public import Sarkozy.RecordExpansion.Variance
public import Sarkozy.Reflection.Gluing

/-! Independent copies of the two half marginals of a normalized diagonal
retain its mixed-moment price and all its uniform one-slot marginals. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Function Sarkozy.TheoremC Sarkozy.RecordExpansion Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper
  Sarkozy.Structured Sarkozy.PartVLaws Sarkozy.DensityChain

variable {V X : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]

private noncomputable def diagonalSample (c : ReflectionCut V) (μ : FiniteLaw (c.Half → X)) :=
  μ.map fun x => c.join x x

private theorem diagonalSample_eq (c : ReflectionCut V) (μ : FiniteLaw (c.Half → X)) :
    signedIntegral (diagonalSample c μ).weight = c.diagonalLaw μ.weight := by
  apply LinearMap.ext; intro f
  change (μ.map (fun x => c.join x x)).expect f = _
  rw [FiniteLaw.expect_map]; rfl

private theorem independentSample_eq (c : ReflectionCut V) (μ : FiniteLaw (c.Half → X)) :
    signedIntegral (c.independentHalves μ μ).weight = indepLaw c μ.weight := by
  apply LinearMap.ext; intro f
  rw [indepLaw,μ.total,div_one,one_smul]
  change ((μ.product μ).map (fun a => c.join a.1 a.2)).expect f = _
  rw [FiniteLaw.expect_map]; rfl

private theorem independentSample_uniform [Nonempty X] (c : ReflectionCut V) (μ : FiniteLaw (c.Half → X))
    (hu : HasUniformMarginals (diagonalSample c μ)) : HasUniformMarginals (c.independentHalves μ μ) := by
  intro v g
  have h := hu v g
  rw [diagonalSample,FiniteLaw.expect_map] at h
  change (μ.expect fun x => g (c.join x x v)) = _ at h
  rw [c.expect_independentHalves]
  by_cases hv : v ∈ c.half <;> simpa only [ReflectionCut.join,hv,dite_true,dite_false,Function.comp_apply,FiniteLaw.expect_const] using h

/-- A product test on independent halves is the product of two masked tests
on the original diagonal. Each slot contributes its norm to exactly one factor. -/
private theorem independentSample_mixed [Nonempty X] (c : ReflectionCut V) (μ : FiniteLaw (c.Half → X)) {q : ℝ}
    (hm : MixedLpBound (diagonalSample c μ) q 1) : MixedLpBound (c.independentHalves μ μ) q 1 := by
  intro f
  let plus (v : V) := if v∈c.half then f v else fun _ => (1:ℝ)
  let minus (v : V) := if v∈c.half then (fun _ => (1:ℝ)) else f v
  let P (g : V → X → ℝ) (x : c.Half → X) := ∏ v,g v (c.join x x v)
  let norm (g : V → X → ℝ) (v : V) := (FiniteLaw.uniform X).lpNorm q (g v)
  have hbound (g : V → X → ℝ) : |μ.expect (P g)| ≤ ∏ v,norm g v := by
    have h := hm g
    rw [diagonalSample,FiniteLaw.expect_map,one_mul] at h
    change |μ.expect (fun x => ∏ v,g v (c.join x x v))| ≤ _ at h
    exact h
  have split (x y : c.Half → X) : (∏ v,f v (c.join x y v)) = P plus x*P minus y := by
    rw [←prod_mul_distrib]
    apply prod_congr rfl; intro v _
    by_cases h : v∈c.half <;> simp [ReflectionCut.join,plus,minus,h]
  have equal (v : V) : norm plus v*norm minus v=norm f v := by
    by_cases h : v∈c.half <;> simp [plus,minus,h,norm,lpNorm_one']
  have h : (c.independentHalves μ μ).expect (fun z => ∏ v,f v (z v))=μ.expect (P plus)*μ.expect (P minus) := by
    rw [ReflectionCut.independentHalves,FiniteLaw.expect_map]
    exact ((μ.product μ).expect_congr (fun p => split p.1 p.2)).trans (FiniteLaw.expect_product_mul ..)
  rw [h,abs_mul,one_mul]
  exact (mul_le_mul (hbound plus) (hbound minus) (abs_nonneg _) (prod_nonneg fun v _ => FiniteLaw.lpNorm_nonneg ..)).trans_eq
    ((prod_mul_distrib).symm.trans (prod_congr rfl fun v _ => equal v))

/-- The product of the actual two reserved marginals has mass one, uniform
marginals, and the same unit mixed price as its normalized physical diagonal. -/
theorem physical_independent_record [Nonempty X] (c : ReflectionCut Slot) (m : (c.Half → X) → ℝ)
    (hm : ∀ z,0 ≤ m z) (K : SlotMeasure X) (hdiag : c.diagonalLaw m=K) (hprob : IsProbability K)
    (hunif : HasUniformSlotMarginals K) {θ : ℝ} (hmix : RecordMoment K θ) :
    IsPositiveRecord (indepLaw c m) ∧ mass (indepLaw c m)=1 ∧ RecordMoment (indepLaw c m) θ := by
  have htotal : ∑ z,m z=1 := by
    have h := hprob.2
    rw [←hdiag] at h
    simpa only [mass,diagonalLaw_apply,mul_one] using h
  let μ : FiniteLaw (c.Half → X) := ⟨m,hm,htotal⟩
  let ν := diagonalSample c μ
  let ind := c.independentHalves μ μ
  have he : signedIntegral ν.weight=K := (diagonalSample_eq c μ).trans hdiag
  have hind : signedIntegral ind.weight=indepLaw c m := independentSample_eq c μ
  have hu : HasUniformMarginals ν := by
    intro v g
    rw [FiniteLaw.expect_eq_signedIntegral,he,FiniteLaw.expect_uniform,hunif,hprob.2,one_mul]
  obtain ⟨ξ,hξ,hLp⟩ := hmix (hprob.2 ▸ zero_lt_one)
  have heq : ξ=ν := FiniteLaw.ext fun z => by rw [hξ z,hprob.2,div_one,←he,Structured.lawDensity_signedIntegral_eq]
  rw [heq] at hLp
  rw [←hind]
  have hmass := mass_signedIntegral ind
  refine ⟨isPositiveRecord_signedIntegral ind (independentSample_uniform c μ hu),hmass,?_⟩
  intro _
  exact ⟨ind,fun z => by rw [hmass,div_one,Structured.lawDensity_signedIntegral_eq],independentSample_mixed c μ hLp⟩

end Sarkozy.RecordInduction.Selected.Repair
