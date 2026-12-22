module

public import Supplement.PhysicalSelectedFiniteUpperExcessCaps
import all Supplement.PhysicalSelectedFiniteUpperExcessCaps
import all Supplement.PhysicalSelectedFiniteUpperChannelProducts
import all Supplement.PhysicalSelectedFiniteUpperGramParity
import all Supplement.PhysicalSelectedFiniteUpperGramSupports

/-! First variation of both nonnegative parity polynomials. Each
remainder is charged at its own site and retains the parity of all other
factors. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
open Finset Sarkozy.RecordExpansion
open Classical
variable {J : Type} [Fintype J] [DecidableEq J]

private theorem parity_step {u v l m E O e o ds da : ℝ} (u0 : 0≤u) (v0 : 0≤v)
    (E0 : 0≤E) (O0 : 0≤O) (Ee : e≤E) (Oo : o≤O) (ul : l≤u) (vm : m≤v)
    (hE : E-e≤ds*E+da*O) (hO : O-o≤ds*O+da*E) :
    ((1+u)*E+v*O)-((1+l)*e+m*o) ≤
      (u-l+ds)*((1+u)*E+v*O)+(v-m+da)*((1+u)*O+v*E) := by
  have e' : e≤(1+u)*E+v*O := by nlinarith only [Ee,mul_nonneg u0 E0,mul_nonneg v0 O0]
  have o' : o≤(1+u)*O+v*E := by nlinarith only [Oo,mul_nonneg u0 O0,mul_nonneg v0 E0]
  have he := mul_le_mul_of_nonneg_left hE (show 0≤1+u by linarith only [u0])
  have ho := mul_le_mul_of_nonneg_left hO v0
  have nl := mul_le_mul_of_nonneg_left e' (sub_nonneg.mpr ul)
  have nm := mul_le_mul_of_nonneg_left o' (sub_nonneg.mpr vm)
  linarith only [he,ho,nl,nm]

omit [Fintype J] in
private theorem parity_insert (s : Finset J) (a : J) (h : a∉s) (p : J → ChangeType → ℝ) :
    evenProd (insert a s) p=(1+p a .sym)*evenProd s p+p a .skew*oddProd s p ∧
    oddProd (insert a s) p=(1+p a .sym)*oddProd s p+p a .skew*evenProd s p := by
  unfold evenProd oddProd posProd negProd
  rw [prod_insert h,prod_insert h]
  constructor <;> ring

omit [Fintype J] in
private theorem parity_deformation (s : Finset J) (p r : J → ChangeType → ℝ)
    (r0 : ∀a e,0≤r a e) (rp : ∀a e,r a e≤p a e) :
    let d := fun e=>∑a∈s,(p a e-r a e)
    evenProd s r ≤ evenProd s p ∧ oddProd s r ≤ oddProd s p ∧
    evenProd s p-evenProd s r≤d .sym*evenProd s p+d .skew*oddProd s p ∧
    oddProd s p-oddProd s r≤d .sym*oddProd s p+d .skew*evenProd s p := by
  dsimp only
  induction s using Finset.induction_on with
  | empty =>
    simp [evenProd,oddProd,posProd,negProd]
  | @insert a s off ih =>
    obtain ⟨er,or,ed,od⟩ := ih
    have p0 := fun j e=>(r0 j e).trans (rp j e)
    obtain ⟨Ep,Op,_,_⟩ := parity_products s p p0
    obtain ⟨Er,Or,_,_⟩ := parity_products s r r0
    obtain ⟨piE,piO⟩ := parity_insert s a off p
    obtain ⟨riE,riO⟩ := parity_insert s a off r
    rw [piE,piO,riE,riO,sum_insert off,sum_insert off]
    have sym := add_le_add (le_refl (1:ℝ)) (rp a .sym)
    have zp : 0≤1+p a .sym := by linarith only [p0 a .sym]
    exact ⟨add_le_add (mul_le_mul sym er Er zp) (mul_le_mul (rp a .skew) or Or (p0 a .skew)),
      add_le_add (mul_le_mul sym or Or zp) (mul_le_mul (rp a .skew) er Er (p0 a .skew)),
      parity_step (p0 a .sym) (p0 a .skew) Ep Op er or (rp a .sym) (rp a .skew) ed od,
      parity_step (p0 a .sym) (p0 a .skew) Op Ep or er (rp a .sym) (rp a .skew) od ed⟩

private theorem series_split (S : Finset J) (b : J → ℝ) (p : J → ChangeType → ℝ) (nz : ∀a,b a≠0) :
    let k := fun a e=>p a e/b a
    orientedSeries S b p=(∏a,b a)*(evenProd (univ \ S) k*(evenProd S k-1)+oddProd (univ \ S) k*oddProd S k) := by
  intro k
  unfold orientedSeries
  simp_rw [normalized_scalar b p nz]
  rw [←mul_sum,touching_restricted]
  apply congrArg (_*·)
  have sub : (choicesOn (univ \ S)).filter (fun κ=>Even (skewSites κ).card)⊆
      (choicesOn (univ : Finset J)).filter (fun κ=>Even (skewSites κ).card) :=
    fun κ h=>mem_filter.mpr ⟨choices_subset (subset_univ _) (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  rw [sum_sdiff_eq_sub sub,even_sum,even_sum]
  change (posProd univ k+negProd univ k)/2-_=_
  have pos : posProd univ k=posProd (univ \ S) k*posProd S k := (prod_sdiff (subset_univ S)).symm
  have neg : negProd univ k=negProd (univ \ S) k*negProd S k := (prod_sdiff (subset_univ S)).symm
  rw [pos,neg]
  unfold evenProd oddProd
  ring

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
