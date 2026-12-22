module

public import Supplement.PhysicalSelectedJointVarianceExterior

/-! Sample one alternative spectator per site with probability proportional
to its mass. The sampled law has at most the total mass, has the same
normalized moment, and its own probability restores its original measure. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.RecordMixture

open Finset Sarkozy.TheoremC Sarkozy.Comparison Sarkozy.Structured Sarkozy.RecordExpansion
  Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityChain Sarkozy.EnvelopeInputs
open Classical
set_option maxRecDepth 8192

variable {T X : Type} [Fintype T] [Nonempty T] [Fintype X] [DecidableEq X] [Nonempty X]

noncomputable def probability (m : T → ℝ) (i : T) : ℝ :=
  if (∑j,m j)=0 then (Fintype.card T:ℝ)⁻¹ else m i/(∑j,m j)

theorem probability_nonneg (m : T → ℝ) (hm : ∀i,0 ≤ m i) (i : T) : 0 ≤ probability m i := by
  unfold probability
  split_ifs
  · positivity
  · exact div_nonneg (hm i) (sum_nonneg (fun j _ => hm j))

theorem sum_probability (m : T → ℝ) : (∑i,probability m i)=1 := by
  by_cases z : (∑j,m j)=0
  · simp only [probability,ite_eq_left z,sum_const,card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)
  · simp only [probability,ite_eq_right z,←sum_div,div_self z]

noncomputable def raiseMass (K : T → SlotMeasure X) (i : T) : SlotMeasure X :=
  ((∑t,mass (K t))/mass (K i)) • K i

omit [Fintype T] [Nonempty T] [Nonempty X] in
private theorem measure_zero (K : SlotMeasure X) (pos : IsNonneg K) (z : mass K=0) : K=0 := by
  apply LinearMap.ext
  intro f
  rw [apply_eq_sum_lawDensity K f]
  simp only [lawDensity_eq_zero_of_mass pos z,zero_mul,sum_const_zero,LinearMap.zero_apply]

omit [Fintype T] [Nonempty T] in
private theorem moment_scale (K : SlotMeasure X) {θ a : ℝ} (a0 : 0 ≤ a) (hm : RecordMoment K θ) :
    RecordMoment (a • K) θ := by
  have mass_eq : mass (a • K)=a*mass K := rfl
  intro h
  rw [mass_eq] at h
  have both : 0 < a ∧ 0 < mass K := (mul_pos_iff.mp h).resolve_right (fun z => a0.not_gt z.1)
  obtain ⟨μ,weights,mom⟩ := hm both.2
  refine ⟨μ,fun x=>?_,mom⟩
  rw [weights,mass_eq,RecordExpansion.lawDensity_smul]
  field_simp [both.1.ne',both.2.ne']

omit [Nonempty T] in
theorem raised_facts (K : T → SlotMeasure X) {θ : ℝ} (pp : ∀i,IsPositiveRecord (K i))
    (hm : ∀i,RecordMoment (K i) θ) (i : T) :
    IsPositiveRecord (raiseMass K i) ∧ RecordMoment (raiseMass K i) θ ∧ mass (raiseMass K i) ≤ ∑j,mass (K j) := by
  have m0 (t : T) : 0 ≤ mass (K t) := TheoremCBlock.ComparisonData.mass_nonneg_of_nonneg (pp t).1
  have total : 0 ≤ ∑j,mass (K j) := sum_nonneg fun t _ => m0 t
  have scale := div_nonneg total (m0 i)
  refine ⟨isPositiveRecord_smul (pp i) scale,moment_scale (K i) scale (hm i),?_⟩
  change (∑j,mass (K j))/mass (K i)*mass (K i) ≤ _
  by_cases z : mass (K i)=0
  · simp only [z,div_zero,mul_zero];exact total
  · rw [div_mul_cancel₀ _ z]

omit [Nonempty T] [Nonempty X] in
theorem restore (K : T → SlotMeasure X) (pp : ∀i,IsPositiveRecord (K i)) (i : T) :
    probability (fun t => mass (K t)) i • raiseMass K i=K i := by
  have m0 (t : T) : 0 ≤ mass (K t) := TheoremCBlock.ComparisonData.mass_nonneg_of_nonneg (pp t).1
  by_cases z : mass (K i)=0
  · have k0 := measure_zero (K i) (pp i).1 z
    simp only [raiseMass,k0,smul_zero]
  · have total : (∑j,mass (K j))≠0 := ((lt_of_le_of_ne (m0 i) (Ne.symm z)).trans_le
      (single_le_sum (f:=fun t => mass (K t)) (fun t _ => m0 t) (mem_univ i))).ne'
    simp only [probability,ite_eq_right total,raiseMass,smul_smul,div_mul_div_cancel₀ total,div_self z,one_smul]

end Sarkozy.RecordInduction.Selected.Repair.RecordMixture
