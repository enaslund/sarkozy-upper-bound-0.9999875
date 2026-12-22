module

public import Supplement.PhysicalSelectedFiniteUpperChannelPrices
public import Supplement.PhysicalSelectedFiniteUpperGramParity
import all Supplement.PhysicalSelectedFiniteUpperGramParity
import all Supplement.PhysicalSelectedFiniteUpperGramSupports

/-! Exact parity projection for all words of even skew degree touching a
specified site set, with a variable unmarked background at every site. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
open Finset Sarkozy.RecordExpansion
open Classical
/-- The visibly even-skew scalar series restricted to nonempty upper support. -/
noncomputable def orientedSeries {J : Type} [Fintype J] [DecidableEq J] (S : Finset J)
    (b : J → ℝ) (p : J → ChangeType → ℝ) := ∑κ∈touchingEven S,∏a,scalarEntry p b a (κ a)

variable {J : Type} [Fintype J] [DecidableEq J]

/-- Half of the sum of the two parity products on a set of sites. -/
noncomputable def parityEvenValue (s : Finset J) (b : J → ℝ) (p : J → ChangeType → ℝ) :=
  ((∏a∈s,(b a+p a .sym+p a .skew))+(∏a∈s,(b a+p a .sym-p a .skew)))/2

private theorem disjoint_off (m u : Finset J) : m⊆univ \ u ↔ Disjoint m u := by
  constructor
  · exact fun h=>disjoint_left.mpr fun a ha hu=>(mem_sdiff.mp (h ha)).2 hu
  · exact fun h a ha=>mem_sdiff.mpr ⟨mem_univ a,disjoint_left.mp h ha⟩

private theorem touching_restricted (u : Finset J) :
    touchingEven u=(choicesOn (univ : Finset J)).filter (fun κ=>Even (skewSites κ).card) \
      (choicesOn (univ \ u)).filter (fun κ=>Even (skewSites κ).card) := by
  ext κ
  simp only [touchingEven,choicesOn,mem_sdiff,mem_filter,mem_univ,true_and,subset_univ,disjoint_off]
  tauto

omit [DecidableEq J] in
private theorem normalized_scalar (b : J → ℝ) (p : J → ChangeType → ℝ) (nz : ∀a,b a≠0)
    (κ : J → Option ChangeType) :
    (∏a,scalarEntry p b a (κ a))=(∏a,b a)*(∏a,priceSlot (fun i e=>p i e/b i) a (κ a)) := by
  rw [←prod_mul_distrib]
  apply prod_congr rfl
  intro a _
  cases he : κ a with
  | none => simp [scalarEntry,priceSlot]
  | some e => simp only [scalarEntry,Option.elim_some,priceSlot];field_simp [nz a]

private theorem region_product (s : Finset J) (b q : J → ℝ) (nz : ∀a,b a≠0) :
    (∏a,b a)*(∏a∈s,(q a/b a))=(∏a∈univ \ s,b a)*(∏a∈s,q a) := by
  rw [←prod_sdiff (subset_univ s) (f:=b),mul_assoc,←prod_mul_distrib]
  apply congrArg (_*·)
  exact prod_congr rfl fun a _=>by field_simp [nz a]

private theorem scaled_even_value (s : Finset J) (b : J → ℝ) (p : J → ChangeType → ℝ) (nz : ∀a,b a≠0) :
    (∏a,b a)*((posProd s (fun a e=>p a e/b a)+negProd s (fun a e=>p a e/b a))/2)=
      (∏a∈univ \ s,b a)*parityEvenValue s b p := by
  have addp (a) : 1+p a .sym/b a+p a .skew/b a=(b a+p a .sym+p a .skew)/b a := by field_simp [nz a]
  have subp (a) : 1+p a .sym/b a-p a .skew/b a=(b a+p a .sym-p a .skew)/b a := by field_simp [nz a]
  unfold posProd negProd parityEvenValue
  rw [←mul_div_assoc,mul_add,prod_congr rfl (fun a _=>addp a),prod_congr rfl (fun a _=>subp a),
    region_product s b _ nz,region_product s b _ nz]
  ring

/-- Product formula with no signed-word or even-subset enumeration. -/
theorem orientedSeries_product (S : Finset J) (b : J → ℝ) (p : J → ChangeType → ℝ) (nz : ∀a,b a≠0) :
    orientedSeries S b p=parityEvenValue univ b p-
      (∏a∈S,b a)*parityEvenValue (univ \ S) b p := by
  unfold orientedSeries
  simp_rw [normalized_scalar b p nz]
  rw [←mul_sum,touching_restricted]
  have sub : (choicesOn (univ \ S)).filter (fun κ=>Even (skewSites κ).card)⊆
      (choicesOn (univ : Finset J)).filter (fun κ=>Even (skewSites κ).card) :=
    fun κ h=>mem_filter.mpr ⟨choices_subset (subset_univ _) (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  rw [sum_sdiff_eq_sub sub,even_sum,even_sum,mul_sub,scaled_even_value _ b p nz,scaled_even_value _ b p nz]
  have eq : (univ : Finset J) \ (univ \ S)=S := by ext a;simp
  simp [eq]

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
