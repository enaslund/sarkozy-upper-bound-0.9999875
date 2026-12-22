module

public import Supplement.SelectedUpperRowLayerCycleLaw
public import Supplement.SelectedUpperRowSignedCube
public import Supplement.SelectedUpperRowTripleCollision

/-! The physical six-edge cycle on one rotation orbit. All 51 nonstars
and every cross collision are priced under the actual product reference. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerCycles
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.ExtractionK Sarkozy.Labellings
open Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles Sarkozy.Extraction Sarkozy.PositiveRoots
open ReservedFold.FoldProduct (mark expect_mark)
variable {p : ℕ} [Fact p.Prime]
variable (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
  (hb : Function.Injective (fun v : Fin 2×Fin 3=>b v.1 v.2)) (t : Fin 2)

theorem atom_bound (x : T p) : (ref hp h3 W b hb t).weight x ≤ 125/(p:ℝ)^3 := by
  change (∏ i,(coord hp h3 W b hb t i).weight (x i)) ≤ _
  have p0 : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  apply (prod_le_prod₀ (g:=fun _ : Fin 3 => 5/(p:ℝ)) (fun i _=>(coord hp h3 W b hb t i).nonneg _)
    (fun i _=>(coord_density hp h3 W b hb t i (x i)).trans (div_le_div_of_nonneg_right (by norm_num) p0.le))).trans
  norm_num

private theorem cycle_masks : nonstars (Coll.pairSet sign) = Layer.masks51 := by decide +kernel

theorem nonstar : FormBound (ref hp h3 W b hb t) (Coll.nsKer sign) (100000*(√(p:ℝ))⁻¹^2) := by
  let μ := ref hp h3 W b hb t
  have H := formBound_sum (nonstars (Coll.pairSet sign))
    (μ:=μ) (K:=fun S x y=>∏ e∈S,chiPair sign e x y) (e:=fun _=>(p:ℝ)^2*(125/(p:ℝ)^3))
    (fun S hS=>SignedCube.mask_form μ (by positivity) (atom_bound hp h3 W b hb t) (by omega) sign S (cycle_masks ▸ hS))
  apply FormBound.mono H
  rw [sum_const,nsmul_eq_mul,cycle_masks,show Layer.masks51.card=51 by decide +kernel,inv_pow,Real.sq_sqrt (Nat.cast_nonneg p)]
  have p0 : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  field_simp
  norm_num

def rows (b : Y p) (t : Fin 2) := Fintype.piFinset (allowed b t)

open Classical in
theorem ref_uniform (x : T p) : (ref hp h3 W b hb t).weight x =
    if x∈rows b t then ((rows b t).card:ℝ)⁻¹ else 0 := by
  change (∏ i,if x i∈allowed b t i then ((allowed b t i).card:ℝ)⁻¹ else 0)=_
  by_cases H : ∀ i,x i∈allowed b t i
  · simp [rows,Fintype.mem_piFinset,H,Fintype.card_piFinset,prod_inv_distrib]
  · obtain ⟨i,hi⟩ := not_forall.mp H
    have h0 := prod_eq_zero (s:=univ) (f:=fun j=>if x j∈allowed b t j then ((allowed b t j).card:ℝ)⁻¹ else 0)
      (mem_univ i) (ite_eq_right hi)
    simpa [rows,Fintype.mem_piFinset,H] using h0

theorem collision : FormBound (ref hp h3 W b hb t) (pinKer sign) (100000*(√(p:ℝ))⁻¹^2) := by
  have hp0 : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have site (j : Fin 3) (u : ZMod p) : (ref hp h3 W b hb t).expect (fun y=>mark (y j=u)) ≤ (4001/1000)/(p:ℝ) := by
    rw [StarOps.expect_eval (coord hp h3 W b hb t) j (fun a=>mark (a=u)),expect_mark]
    exact coord_density hp h3 W b hb t j u
  apply FormBound.mono (TripleCollision.uniform_form _ _ sign (ref_uniform hp h3 W b hb t) _ (by positivity) site)
  rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg p)]
  field_simp
  norm_num

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerCycles
