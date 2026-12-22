module

public import Supplement.PhysicalSelectedFiniteUpperRemainderParity
import all Supplement.PhysicalSelectedFiniteUpperRemainderParity
import all Supplement.PhysicalSelectedFiniteUpperExcessCaps
import all Supplement.PhysicalSelectedFiniteUpperGramParity

/-! The bound for genuinely nonraw words marked at a complementary site.
The first-order price counts the variation of the actual two positive
parity polynomials with the same unchanged background. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
open Finset Sarkozy.RecordExpansion
open Classical
variable {J : Type} [Fintype J] [DecidableEq J]

omit [Fintype J] [DecidableEq J] in
private theorem agree_parity (S : Finset J) (p r : J → ChangeType → ℝ)
    (h : ∀a∈S,∀e,p a e=r a e) : evenProd S p=evenProd S r ∧ oddProd S p=oddProd S r := by
  have pos : posProd S p=posProd S r := prod_congr rfl fun a ha=>by rw [h a ha,h a ha]
  have neg : negProd S p=negProd S r := prod_congr rfl fun a ha=>by rw [h a ha,h a ha]
  simp only [evenProd,oddProd,pos,neg,and_self]

theorem marked_excess_le (S : Finset J) (b : J → ℝ) (p r : J → ChangeType → ℝ)
    (r0 : ∀a e,0≤r a e) (rp : ∀a e,r a e≤p a e) (b1 : ∀a,1≤b a)
    (same : ∀a∈S,∀e,p a e=r a e) (ds da : ℝ)
    (hs : (∑a∈univ \ S,(p a .sym-r a .sym))≤ds) (ha : (∑a∈univ \ S,(p a .skew-r a .skew))≤da) :
    let T := univ \ S
    let E := fun t : Finset J=>Real.exp (∑a∈t,p a .sym)*Real.cosh (∑a∈t,p a .skew)
    let O := fun t : Finset J=>Real.exp (∑a∈t,p a .sym)*Real.sinh (∑a∈t,p a .skew)
    orientedSeries S b p-orientedSeries S b r≤(∏a,b a)*
      ((ds*E T+da*O T)*(E S-1)+(ds*O T+da*E T)*O S) := by
  intro T E O
  let k := fun a e=>p a e/b a
  let l := fun a e=>r a e/b a
  have p0 := fun a e=>(r0 a e).trans (rp a e)
  have bpos (a : J) : 0 < b a := zero_lt_one.trans_le (b1 a)
  have l0 (a : J) (e) : 0≤l a e := div_nonneg (r0 a e) (bpos a).le
  have k0 (a : J) (e) : 0≤k a e := div_nonneg (p0 a e) (bpos a).le
  have lk (a : J) (e) : l a e≤k a e := div_le_div_of_nonneg_right (rp a e) (bpos a).le
  have kp (a : J) (e) : k a e≤p a e := div_le_self (p0 a e) (b1 a)
  have sr := series_split S b r (fun a=>(bpos a).ne')
  have sp := series_split S b p (fun a=>(bpos a).ne')
  have eql := agree_parity S k l (fun a h e=>congrArg (·/b a) (same a h e))
  have fact : orientedSeries S b p-orientedSeries S b r=(∏a,b a)*
      ((evenProd T k-evenProd T l)*(evenProd S k-1)+(oddProd T k-oddProd T l)*oddProd S k) := by
    change orientedSeries S b r=(∏a,b a)*(evenProd T l*(evenProd S l-1)+oddProd T l*oddProd S l) at sr
    change orientedSeries S b p=(∏a,b a)*(evenProd T k*(evenProd S k-1)+oddProd T k*oddProd S k) at sp
    rw [sp,sr,←eql.1,←eql.2]
    ring
  have cap (t : Finset J) : evenProd t k≤E t ∧ oddProd t k≤O t := by
    obtain ⟨e,o,_,_⟩ := parity_deformation t p k k0 kp
    obtain ⟨_,_,e',o'⟩ := parity_products t p p0
    exact ⟨e.trans e',o.trans o'⟩
  let diff (e : ChangeType) := ∑a∈T,(k a e-l a e)
  have diff0 (e) : 0≤diff e := sum_nonneg fun a _=>sub_nonneg.mpr (lk a e)
  have diffle (e) : diff e ≤ ∑a∈T,(p a e-r a e) := by
    apply sum_le_sum; intro a _
    change p a e/b a-r a e/b a≤_
    rw [←sub_div]
    exact div_le_self (sub_nonneg.mpr (rp a e)) (b1 a)
  have hs' := (diffle .sym).trans hs
  have ha' := (diffle .skew).trans ha
  have ds0 := (diff0 .sym).trans hs'
  have da0 := (diff0 .skew).trans ha'
  have ce := cap T
  have cu := cap S
  obtain ⟨ep,op,_,_⟩ := parity_products T k k0
  obtain ⟨_,ou,_,_⟩ := parity_products S k k0
  obtain ⟨_,_,dE,dO⟩ := parity_deformation T k l l0 lk
  have D1 := dE.trans (add_le_add (mul_le_mul hs' ce.1 ep ds0) (mul_le_mul ha' ce.2 op da0))
  have D2 := dO.trans (add_le_add (mul_le_mul hs' ce.2 op ds0) (mul_le_mul ha' ce.1 ep da0))
  rw [fact]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun a _=>(bpos a).le)
  exact add_le_add (mul_le_mul D1 (sub_le_sub_right cu.1 1) (sub_nonneg.mpr (even_ge_one S k k0))
    (add_nonneg (mul_nonneg ds0 (ep.trans ce.1)) (mul_nonneg da0 (op.trans ce.2))))
    (mul_le_mul D2 cu.2 ou (add_nonneg (mul_nonneg ds0 (op.trans ce.2)) (mul_nonneg da0 (ep.trans ce.1))))

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
