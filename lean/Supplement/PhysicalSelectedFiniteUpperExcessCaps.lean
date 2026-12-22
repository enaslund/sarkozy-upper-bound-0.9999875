module

public import Supplement.PhysicalSelectedFiniteUpperChannelProducts
import all Supplement.PhysicalSelectedFiniteUpperChannelProducts
import all Supplement.PhysicalSelectedFiniteUpperGramParity
import all Supplement.PhysicalSelectedFiniteUpperGramSupports

/-! A word containing a positive remainder must change a site outside
the finite upper support as well. Complete the two nonempty supports at
their matched parities without using any lower bound on the raw totals. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
open Finset Sarkozy.RecordExpansion
open Classical
variable {J : Type} [Fintype J] [DecidableEq J]

private def actsOutside (S : Finset J) (κ : J → Option ChangeType) :=
  ¬markedSites κ ⊆ S

private theorem raw_outside (S : Finset J) (p r : J → ChangeType → ℝ) (b : J → ℝ)
    (p0 : ∀a e,0≤p a e) (r0 : ∀a e,0≤r a e) (b1 : ∀a,1≤b a)
    (same : ∀a∈S,∀e,p a e=r a e) :
    orientedSeries S b p-orientedSeries S b r ≤ (∏a,b a)*
      ∑κ∈(touchingEven S).filter (actsOutside S),∏a,priceSlot p a (κ a) := by
  unfold orientedSeries
  rw [←sum_sub_distrib,mul_sum,sum_filter]
  apply sum_le_sum
  intro κ _
  by_cases active : actsOutside S κ
  · rw [ite_eq_left active]
    have nonneg : 0≤∏a,scalarEntry r b a (κ a) :=
      prod_nonneg fun a _=>by cases h : κ a with
                              | none => exact zero_le_one.trans (b1 a)
                              | some e => exact r0 a e
    refine (sub_le_self _ nonneg).trans ?_
    rw [←prod_mul_distrib]
    apply prod_le_prod₀
    · intro a _
      cases h : κ a with
      | none => exact zero_le_one.trans (b1 a)
      | some e => exact p0 a e
    · intro a _
      cases h : κ a with
      | none => simp [scalarEntry,priceSlot]
      | some e => exact le_mul_of_one_le_left (p0 a e) (b1 a)
  · have subset : markedSites κ ⊆ S := not_not.mp active
    have eq : (∏a,scalarEntry p b a (κ a))=∏a,scalarEntry r b a (κ a) := by
      apply prod_congr rfl
      intro a _
      cases h : κ a with
      | none => rfl
      | some e => exact same a (subset (by simp [markedSites,h])) e
    rw [ite_eq_right active,eq,sub_self]

private theorem touched_inside (S : Finset J) :
    (touchingEven S).filter (fun κ=>¬actsOutside S κ)=
      ((choicesOn S).filter (fun κ=>Even (skewSites κ).card)).erase (fun _=>none) := by
  ext κ
  simp only [touchingEven,choicesOn,mem_filter,mem_univ,true_and,actsOutside,not_not,mem_erase]
  constructor
  · rintro ⟨⟨meet,ev⟩,inside⟩
    refine ⟨?_,inside,ev⟩
    rintro rfl
    exact meet (disjoint_left.mpr (fun a h _=>by simp [markedSites] at h))
  · rintro ⟨nz,inside,ev⟩
    refine ⟨⟨?_,ev⟩,inside⟩
    intro dis
    apply nz
    funext a
    cases h : κ a with
    | none => rfl
    | some e =>
      have hκ : a∈markedSites κ := by simp [markedSites,h]
      exact (disjoint_left.mp dis hκ (inside hκ)).elim

private theorem marked_product (S : Finset J) (p : J → ChangeType → ℝ) :
    (∑κ∈(touchingEven S).filter (actsOutside S),∏a,priceSlot p a (κ a))=
      (evenProd (univ \ S) p-1)*(evenProd S p-1)+oddProd (univ \ S) p*oddProd S p := by
  let w (κ : J → Option ChangeType) := ∏a,priceSlot p a (κ a)
  let zero := fun _ : J=>(none : Option ChangeType)
  let full (t : Finset J) := (choicesOn t).filter fun κ=>Even (skewSites κ).card
  have contains : zero∈full S := by
    simp only [full,choicesOn,mem_filter,mem_univ,true_and]
    have ss : markedSites zero=∅ := by ext a;simp [zero,markedSites]
    have ee : skewSites zero=∅ := by ext a;simp [zero,skewSites]
    rw [ss,ee]
    exact ⟨empty_subset _,by simp⟩
  have dis := sum_filter_add_sum_filter_not (touchingEven S) (actsOutside S) w
  rw [touched_inside] at dis
  have z := add_sum_erase (full S) w contains
  have wz : w zero=1 := by simp [w,zero,priceSlot]
  rw [wz] at z
  have up : (∑κ∈full S,w κ)=evenProd S p := even_sum S p
  rw [up] at z
  have total : (∑κ∈touchingEven S,w κ)=evenProd univ p-evenProd (univ \ S) p := by
    have sub : full (univ \ S)⊆full univ :=
      fun κ h=>mem_filter.mpr ⟨choices_subset (subset_univ _) (mem_filter.mp h).1,(mem_filter.mp h).2⟩
    rw [touching_restricted,sum_sdiff_eq_sub sub]
    exact congrArg₂ (·-·) (even_sum _ p) (even_sum _ p)
  rw [total] at dis
  have plus : posProd univ p=posProd (univ \ S) p*posProd S p := (prod_sdiff (subset_univ S)).symm
  have minus : negProd univ p=negProd (univ \ S) p*negProd S p := (prod_sdiff (subset_univ S)).symm
  change (∑κ∈(touchingEven S).filter (actsOutside S),w κ)=_
  change (∑κ∈(touchingEven S).filter (actsOutside S),w κ)+(∑κ∈(full S).erase zero,w κ)=_ at dis
  unfold evenProd oddProd at *
  rw [plus,minus] at dis
  linarith only [z,dis]

private theorem even_ge_one (s : Finset J) (p : J → ChangeType → ℝ) (hp : ∀a e,0≤p a e) : 1≤evenProd s p := by
  let z := fun _ : J=>(none : Option ChangeType)
  have mem : z∈(choicesOn s).filter (fun κ=>Even (skewSites κ).card) := by
    simp only [choicesOn,mem_filter,mem_univ,true_and]
    have zz : markedSites z=∅ := by ext a;simp [markedSites,z]
    have ss : skewSites z=∅ := by ext a;simp [skewSites,z]
    rw [zz,ss]
    exact ⟨empty_subset _,by simp⟩
  have lower := single_le_sum (f:=fun κ : J → Option ChangeType=>∏a,priceSlot p a (κ a))
    (fun κ _=>prod_nonneg fun a _=>by cases κ a with | none=>exact zero_le_one | some e=>exact hp a e) mem
  rw [even_sum] at lower
  simpa only [z,priceSlot,prod_const_one,evenProd] using lower

/-- The positive excess vanishes when all changed records belong to the upper set. -/
theorem positive_excess_le (S : Finset J) (b : J → ℝ) (p r : J → ChangeType → ℝ)
    (p0 : ∀a e,0≤p a e) (r0 : ∀a e,0≤r a e) (b1 : ∀a,1≤b a) (same : ∀a∈S,∀e,p a e=r a e) :
    let es := fun t : Finset J=>Real.exp (∑a∈t,p a .sym)*Real.cosh (∑a∈t,p a .skew)-1
    let os := fun t : Finset J=>Real.exp (∑a∈t,p a .sym)*Real.sinh (∑a∈t,p a .skew)
    orientedSeries S b p-orientedSeries S b r ≤
      (∏a,b a)*(es (univ \ S)*es S+os (univ \ S)*os S) := by
  refine (raw_outside S p r b p0 r0 b1 same).trans (mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun a _=>zero_le_one.trans (b1 a)))
  rw [marked_product]
  obtain ⟨_,oo,ooe,ooo⟩ := parity_products (univ \ S) p p0
  obtain ⟨_,so,se,ss⟩ := parity_products S p p0
  exact add_le_add (mul_le_mul (sub_le_sub_right ooe 1) (sub_le_sub_right se 1) (sub_nonneg.mpr (even_ge_one _ p p0))
    (sub_nonneg.mpr ((even_ge_one _ p p0).trans ooe))) (mul_le_mul ooo ss so (oo.trans ooo))

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
