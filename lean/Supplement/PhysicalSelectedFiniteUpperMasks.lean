module

public import Supplement.PhysicalSelectedFiniteUpperClosing
public import Supplement.PhysicalSelectedJointTruncation

/-! Sum the square-conductor prices only on supports that touch a chosen set.
The difference of the two products is used only after the exact disjoint
partition, before taking any upper bounds. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Finset Sarkozy.BlockFrame Sarkozy.PartVLaws Sarkozy.TheoremC Sarkozy.PaperFrame
  Sarkozy.RecordExpansion Sarkozy.RecordInduction.Production

section Masks
variable {J : Type} [Fintype J] [DecidableEq J]

/-- Masks supported in a given set of atoms. -/
noncomputable def masks (s : Finset J) : Finset (J → Bool) := open Classical in
  univ.filter fun f => ∀ a, f a = true → a ∈ s

/-- Masks supported in s which mark at least one member of u. -/
noncomputable def marked (s u : Finset J) : Finset (J → Bool) := masks s \ masks (s \ u)

theorem mem_marked {s u : Finset J} {f : J → Bool} :
    f ∈ marked s u ↔ (∀ a, f a = true → a ∈ s) ∧ ∃ a ∈ u, f a = true := by
  classical
  simp only [marked,mem_sdiff,masks,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨hf,hn⟩
    refine ⟨hf,?_⟩
    by_contra h
    exact hn fun a ha => ⟨hf a ha,fun hu => h ⟨a,hu,ha⟩⟩
  · rintro ⟨hf,a,hu,ha⟩
    exact ⟨hf,fun h => (h a ha).2 hu⟩

/-- Exact price of a single support. -/
noncomputable def maskWeight (p : J → ℝ) (f : J → Bool) := ∏ a, if f a then p a else 1

theorem masks_weight (p : J → ℝ) (s : Finset J) :
    (∑ f ∈ masks s,maskWeight p f) = ∏ a ∈ s,(1+p a) := by
  classical
  unfold masks maskWeight
  rw [filter_product]
  have atSite (a : J) : 1 + (if a ∈ s then p a else 0) = if a ∈ s then 1+p a else 1 := by
    split <;> simp_all
  simp_rw [atSite]
  exact Fintype.prod_ite_mem _ _

private theorem masks_mono {s t : Finset J} (h : s ⊆ t) : masks s ⊆ masks t := by
  classical
  simp only [masks,Finset.subset_iff,mem_filter,mem_univ,true_and]
  exact fun f hf a ha => h (hf a ha)

/-- Nonempty upper support gives the factor product over the upper sites minus
one, multiplied by the full product outside. No sign or positivity is needed. -/
theorem marked_weight (p : J → ℝ) (s u : Finset J) (hu : u ⊆ s) :
    (∑ f ∈ marked s u,maskWeight p f) =
      (∏ a ∈ s \ u, (1+p a)) * ((∏ a ∈ u,(1+p a)) - 1) := by
  classical
  have h := sum_sdiff (f:=maskWeight p) (masks_mono (sdiff_subset : s \ u ⊆ s))
  rw [masks_weight,masks_weight] at h
  rw [←prod_sdiff hu (f:=fun a => 1+p a)] at h
  unfold marked
  linarith only [h]

/-- The additive remainders on the restricted masks have a stage-independent
multiplicity whenever the number of retained sites is fixed. -/
theorem marked_card (s u : Finset J) : (marked s u).card ≤ 2^s.card := by
  classical
  have h := masks_weight (fun _ : J => (1:ℝ)) s
  simp only [maskWeight,ite_self,prod_const_one,sum_const,nsmul_eq_mul,mul_one,prod_const] at h
  norm_num at h
  have cnt : (masks s).card = 2^s.card := by exact_mod_cast h
  rw [←cnt]
  exact card_le_card sdiff_subset

theorem marked_price_le_exp (p : J → ℝ) (s u : Finset J) (hu : u ⊆ s)
    (hp : ∀ a ∈ s, 0 ≤ p a) {m v : ℝ}
    (hm : ∑ a ∈ s \ u, p a ≤ m) (hv : ∑ a ∈ u, p a ≤ v) :
    (∑ f ∈ marked s u,maskWeight p f) ≤ Real.exp m * (Real.exp v-1) := by
  classical
  rw [marked_weight p s u hu]
  have a := (Sarkozy.DensityChain.prod_one_add_le_exp (s \ u) p
    (fun a ha => hp a (mem_sdiff.mp ha).1)).trans (Real.exp_le_exp.mpr hm)
  have b := (Sarkozy.DensityChain.prod_one_add_le_exp u p
    (fun a ha => hp a (hu ha))).trans (Real.exp_le_exp.mpr hv)
  exact mul_le_mul a (sub_le_sub_right b 1)
    (sub_nonneg.mpr (one_le_prod₀ fun a ha => le_add_of_nonneg_right (hp a (hu ha)))) (Real.exp_nonneg _)

section Tensor
variable {X : J → Type} [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)]

/-- Exact tensor subtraction on masks meeting u, tested by the same linear
functional in both products. -/
theorem marked_expansion (N Q : ∀ b,SlotMeasure (X b)) (s u : Finset J)
    (Z : SlotMeasure (∀ b,X b) →ₗ[ℝ] ℝ) :
    Z (tensorLaw fun a => N a + if a ∈ s then Q a else 0) -
      Z (tensorLaw fun a => N a + if a ∈ s \ u then Q a else 0) =
        ∑ f ∈ marked s u, Z (tensorLaw fun a => if f a then Q a else N a) := by
  classical
  rw [masked_tensor_sum (fun a => a ∈ s) Z N Q,masked_tensor_sum (fun a => a ∈ s \ u) Z N Q]
  change (∑ f ∈ masks s,_) - (∑ f ∈ masks (s \ u),_) = _
  let w (f : J → Bool) := Z (tensorLaw fun a => if f a then Q a else N a)
  change (∑ f ∈ masks s,w f) - (∑ f ∈ masks (s \ u),w f) = ∑ f ∈ masks s \ masks (s \ u),w f
  rw [←sum_sdiff (f:=w) (masks_mono (sdiff_subset : s \ u ⊆ s)),add_sub_cancel_right]

end Tensor
end Masks

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
