module

public import Supplement.PhysicalSelectedJointEvenPrice

/-! Nonnegative three-letter sums on distinct physical blocks are bounded
by completion in the three total prices. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Function Sarkozy.MeanCredit

abbrev BlockDegrees := ℕ × ℕ × ℕ

def patternDegrees {J : Type} [Fintype J] (s : J → MeanSupport.Coarse) : BlockDegrees :=
  ((foldMask s).card,(matchingMask s).card,(genericMask s).card)

noncomputable def patternMonomial {J : Type} [Fintype J] (x v g : J → ℝ) (s : J → MeanSupport.Coarse) :=
  (∏ a∈foldMask s,x a)*(∏ a∈matchingMask s,v a)*(∏ a∈genericMask s,g a)

noncomputable def completedPattern (x v g : ℝ) (d : BlockDegrees) :=
  (x^d.1/(d.1.factorial:ℝ))*(v^d.2.1/(d.2.1.factorial:ℝ))*(g^d.2.2/(d.2.2.factorial:ℝ))

private def patternMasks {J : Type} [Fintype J] (s : J → MeanSupport.Coarse) :=
  (foldMask s,matchingMask s,genericMask s)

private theorem masks_injective {J : Type} [Fintype J] : Injective (patternMasks (J:=J)) := by
  intro s t eq
  have hf : foldMask s=foldMask t := congrArg Prod.fst eq
  have hm : matchingMask s=matchingMask t := congrArg (fun v : Finset J × Finset J × Finset J => v.2.1) eq
  have hg : genericMask s=genericMask t := congrArg (fun v : Finset J × Finset J × Finset J => v.2.2) eq
  funext a
  have e₁ := Finset.ext_iff.mp hf a
  have e₂ := Finset.ext_iff.mp hm a
  have e₃ := Finset.ext_iff.mp hg a
  simp only [foldMask,matchingMask,genericMask,mem_filter,mem_univ,true_and] at e₁ e₂ e₃
  cases hs : s a <;> cases ht : t a <;> simp_all

private theorem three_prod_sum {J : Type} (A B C : Finset J) (x y z : J → ℝ) :
    (∑ t∈A ×ˢ (B ×ˢ C),x t.1*y t.2.1*z t.2.2)=(∑ a∈A,x a)*(∑ b∈B,y b)*(∑ c∈C,z c) := by
  rw [sum_product]
  simp only [sum_product]
  simp_rw [←mul_sum]
  simp_rw [←sum_mul,←mul_sum,←sum_mul]

theorem one_pattern_degree {J : Type} [Fintype J] [DecidableEq J] (W : Finset (J → MeanSupport.Coarse))
    (x v g : J → ℝ) (hx : ∀ a,0≤x a) (hv : ∀ a,0≤v a) (hg : ∀ a,0≤g a) (d : BlockDegrees) :
    (∑ s∈W.filter (fun s => patternDegrees s=d),patternMonomial x v g s)≤
      completedPattern (∑ a,x a) (∑ a,v a) (∑ a,g a) d := by
  classical
  let W₀ := W.filter fun s => patternDegrees s=d
  let Ω : Finset (Finset J × Finset J × Finset J) := (univ.powersetCard d.1) ×ˢ ((univ.powersetCard d.2.1) ×ˢ (univ.powersetCard d.2.2))
  let P (u : Finset J × Finset J × Finset J) := (∏ a∈u.1,x a)*(∏ a∈u.2.1,v a)*(∏ a∈u.2.2,g a)
  have hsub : W₀.image patternMasks⊆Ω := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    have e := (mem_filter.mp hs).2
    change patternDegrees s=d at e
    apply mem_product.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _,congrArg Prod.fst e⟩,mem_product.mpr ⟨?_,?_⟩⟩
    · exact mem_powersetCard.mpr ⟨subset_univ _,congrArg (fun t : BlockDegrees => t.2.1) e⟩
    · exact mem_powersetCard.mpr ⟨subset_univ _,congrArg (fun t : BlockDegrees => t.2.2) e⟩
  have pos (u) : 0 ≤ P u := mul_nonneg (mul_nonneg (prod_nonneg fun a _ => hx a) (prod_nonneg fun a _ => hv a)) (prod_nonneg fun a _ => hg a)
  have bound (r : J → ℝ) (hr : ∀ a,0≤r a) (n) := sum_powersetCard_prod_le r univ (fun a _ => hr a) n
  have low (r : J → ℝ) (hr : ∀ a,0≤r a) (n : ℕ) : 0≤∑ u∈univ.powersetCard n,∏ a∈u,r a :=
    sum_nonneg fun _ _ => prod_nonneg fun a _ => hr a
  calc
    _ = ∑ t∈W₀.image patternMasks,P t := (sum_image (f:=P) masks_injective.injOn).symm
    _ ≤ ∑ t∈Ω,P t := sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => pos u)
    _ = _ := three_prod_sum (univ.powersetCard d.1) (univ.powersetCard d.2.1) (univ.powersetCard d.2.2)
      (fun t : Finset J => ∏ a∈t,x a) (fun t : Finset J => ∏ a∈t,v a) (fun t : Finset J => ∏ a∈t,g a)
    _ ≤ _ := mul_le_mul (mul_le_mul (bound x hx d.1) (bound v hv d.2.1) (low v hv _) ((low x hx _).trans (bound x hx _)))
      (bound g hg d.2.2) (low g hg _) (mul_nonneg ((low x hx _).trans (bound x hx _)) ((low v hv _).trans (bound v hv _)))

/-- Completion by allowing repeated labels in each of the three actual
site-price families. The coefficient is charged once per degree. -/
theorem repeated_pattern_bound {J : Type} [Fintype J] [DecidableEq J] (W : Finset (J → MeanSupport.Coarse))
    (x v g : J → ℝ) (hx : ∀ a,0≤x a) (hv : ∀ a,0≤v a) (hg : ∀ a,0≤g a)
    (R : BlockDegrees → ℝ) (hR : ∀ d∈W.image patternDegrees,0 ≤ R d) :
    (∑ s∈W,R (patternDegrees s)*patternMonomial x v g s)≤
      ∑ d∈W.image patternDegrees,R d*completedPattern (∑ a,x a) (∑ a,v a) (∑ a,g a) d := by
  classical
  rw [←sum_fiberwise_of_maps_to (s:=W) (t:=W.image patternDegrees) (g:=patternDegrees) (fun s hs => mem_image_of_mem _ hs)]
  apply sum_le_sum
  intro d hd
  have e : (∑ s∈W.filter (fun s => patternDegrees s=d),R (patternDegrees s)*patternMonomial x v g s)=
      R d*∑ s∈W.filter (fun s => patternDegrees s=d),patternMonomial x v g s := by
    rw [mul_sum]
    exact sum_congr rfl fun _ hs => by rw [(mem_filter.mp hs).2]
  rw [e]
  exact mul_le_mul_of_nonneg_left (one_pattern_degree W x v g hx hv hg d) (hR d hd)

end Sarkozy.RecordInduction.Selected.Repair
