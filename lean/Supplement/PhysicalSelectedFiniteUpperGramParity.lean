module

public import Supplement.PhysicalSelectedFiniteUpperGramSupports
import all Supplement.PhysicalSelectedFiniteUpperGramSupports

/-! Retain the even skew count when summing sign-labelled changes that
meet an upper block. The two parities at the upper and middle sites agree. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
open Finset Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice
open Classical
variable {J : Type} [Fintype J] [DecidableEq J]

private def negSkew (p : J → ChangeType → ℝ) (a : J) : ChangeType → ℝ
  | .sym => p a .sym
  | .skew => -p a .skew

private theorem signed_weight (p : J → ChangeType → ℝ) (κ : J → Option ChangeType) :
    (∏a,priceSlot (negSkew p) a (κ a))=(-1:ℝ)^(skewSites κ).card * ∏a,priceSlot p a (κ a) := by
  have h (a : J) : priceSlot (negSkew p) a (κ a) =
      (if a∈skewSites κ then (-1:ℝ) else 1)*priceSlot p a (κ a) := by
    cases he : κ a with
    | none => simp [priceSlot,skewSites,he]
    | some e => cases e <;> simp [priceSlot,skewSites,he,negSkew]
  rw [prod_congr rfl (fun a _ => h a),prod_mul_distrib]
  have he : (∏a,if a∈skewSites κ then (-1:ℝ) else 1) = ∏ _a∈skewSites κ,(-1:ℝ) :=
    Finset.prod_ite_mem_eq _ (fun _ => (-1:ℝ))
  rw [he,prod_const]

private def posProd (s : Finset J) (p : J → ChangeType → ℝ) := ∏ a∈s,(1+p a .sym+p a .skew)
private def negProd (s : Finset J) (p : J → ChangeType → ℝ) := ∏ a∈s,(1+p a .sym-p a .skew)

private theorem even_sum (s : Finset J) (p : J → ChangeType → ℝ) :
    (∑κ∈(choicesOn s).filter (fun κ => Even (skewSites κ).card),∏a,priceSlot p a (κ a)) =
    (posProd s p+negProd s p)/2 := by
  have plus : posProd s p=∑ κ∈choicesOn s,∏a,priceSlot p a (κ a) := by
    simpa only [posProd,add_assoc] using (on_sum p s).symm
  have minus : negProd s p=∑ κ∈choicesOn s,∏a,priceSlot (negSkew p) a (κ a) := by
    simpa only [negProd,negSkew,sub_eq_add_neg,add_assoc] using (on_sum (negSkew p) s).symm
  rw [plus,minus,←sum_add_distrib,sum_div,sum_filter]
  apply sum_congr rfl
  intro κ _
  rw [signed_weight]
  by_cases h : Even (skewSites κ).card
  · rw [ite_eq_left h,h.neg_one_pow];ring
  · rw [ite_eq_right h,(Nat.not_even_iff_odd.mp h).neg_one_pow];ring

private noncomputable def evenProd (s : Finset J) (p : J → ChangeType → ℝ) := (posProd s p+negProd s p)/2
private noncomputable def oddProd (s : Finset J) (p : J → ChangeType → ℝ) := (posProd s p-negProd s p)/2

private theorem restricted_even (s u : Finset J) (sub : u ⊆ s) (K : Finset (J → Option ChangeType))
    (hK : ∀ κ∈K,markedSites κ ⊆ s ∧ ¬Disjoint (markedSites κ) u ∧ Even (skewSites κ).card)
    (p : J → ChangeType → ℝ) (hp : ∀ a e,0 ≤ p a e) :
    (∑ κ∈K,∏a,priceSlot p a (κ a)) ≤
      evenProd (s \ u) p*(evenProd u p-1) + oddProd (s \ u) p*oddProd u p := by
  let F := fun κ : J → Option ChangeType => ∏ a,priceSlot p a (κ a)
  let E := fun t : Finset J => (choicesOn t).filter (fun κ => Even (skewSites κ).card)
  have incl : K ⊆ E s \ E (s \ u) := by
    intro κ hk
    obtain ⟨hs,hn,he⟩ := hK κ hk
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hs⟩,he⟩,?_⟩
    intro bad
    exact hn (disjoint_left.mpr fun _ ha => (mem_sdiff.mp ((mem_filter.mp (mem_filter.mp bad).1).2 ha)).2)
  have subE : E (s \ u) ⊆ E s := by
    intro κ hk
    exact mem_filter.mpr ⟨choices_subset sdiff_subset (mem_filter.mp hk).1,(mem_filter.mp hk).2⟩
  have pos (κ : J → Option ChangeType) : 0 ≤ F κ := by
    apply prod_nonneg; intro a _
    cases κ a with
    | none => exact zero_le_one
    | some e => exact hp a e
  have sum := sum_le_sum_of_subset_of_nonneg (f:=F) incl (fun κ _ _ => pos κ)
  rw [sum_sdiff_eq_sub subE] at sum
  dsimp only [F,E] at sum
  rw [even_sum,even_sum] at sum
  have plus : posProd s p = posProd (s \ u) p*posProd u p := (prod_sdiff sub).symm
  have minus : negProd s p = negProd (s \ u) p*negProd u p := (prod_sdiff sub).symm
  rw [plus,minus] at sum
  exact sum.trans_eq (by unfold evenProd oddProd;ring)

omit [Fintype J] in
private theorem parity_products (s : Finset J) (p : J → ChangeType → ℝ) (hp : ∀ a e,0 ≤ p a e) :
    0 ≤ evenProd s p ∧ 0 ≤ oddProd s p ∧
    evenProd s p ≤ Real.exp (∑a∈s,p a .sym)*Real.cosh (∑a∈s,p a .skew) ∧
    oddProd s p ≤ Real.exp (∑a∈s,p a .sym)*Real.sinh (∑a∈s,p a .skew) := by
  obtain ⟨a,b,c,d⟩ := prod_bounds (fun a => p a .sym) (fun a => p a .skew) (fun a => hp a .sym) (fun a => hp a .skew) s
  unfold evenProd oddProd posProd negProd
  exact ⟨by linarith only [a],by linarith only [b],by linarith only [c],by linarith only [d]⟩

/-- The nonempty upper factor uses even upper prices with even outside
prices and odd upper prices with odd outside prices. -/
theorem touching_even_price_le (s u : Finset J) (sub : u ⊆ s) (K : Finset (J → Option ChangeType))
    (hK : ∀ κ∈K,markedSites κ ⊆ s ∧ ¬Disjoint (markedSites κ) u ∧ Even (skewSites κ).card)
    (p : J → ChangeType → ℝ) (hp : ∀ a e,0 ≤ p a e) :
    let es := fun t : Finset J => Real.exp (∑a∈t,p a .sym)*Real.cosh (∑a∈t,p a .skew)
    let os := fun t : Finset J => Real.exp (∑a∈t,p a .sym)*Real.sinh (∑a∈t,p a .skew)
    (∑ κ∈K,∏a,priceSlot p a (κ a)) ≤ es (s \ u)*(es u-1)+os (s \ u)*os u := by
  dsimp only
  obtain ⟨_,om,em,om'⟩ := parity_products (s \ u) p hp
  obtain ⟨_,ou,eu,ou'⟩ := parity_products u p hp
  have epos : 0 ≤ evenProd u p-1 := by
    have h : (fun _ : J => (none : Option ChangeType))∈
        (choicesOn u).filter fun κ => Even (skewSites κ).card := by
      simp only [choicesOn,mem_filter,mem_univ,true_and]
      have a : markedSites (fun _ : J => (none : Option ChangeType))=∅ := by ext i; simp [markedSites]
      have b : skewSites (fun _ : J => (none : Option ChangeType))=∅ := by ext i; simp [skewSites]
      rw [a,b]
      exact ⟨empty_subset _,by simp⟩
    have lower := single_le_sum (f:=fun κ : J → Option ChangeType => ∏a,priceSlot p a (κ a))
      (fun κ _ => prod_nonneg fun a _ => by cases κ a with | none => exact zero_le_one | some e => exact hp a e) h
    rw [even_sum] at lower
    simpa only [priceSlot,prod_const_one,sub_nonneg,evenProd] using lower
  exact (restricted_even s u sub K hK p hp).trans (add_le_add
    (mul_le_mul em (sub_le_sub_right eu 1) epos (mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le))
    (mul_le_mul om' ou' ou (om.trans om')))

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
