module

public import Supplement.SelectedReservedLowMasks
public import Supplement.SelectedReservedLowCellMoment

/-! Sum the two charged cells and control the symmetric Schur row. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate.Low
open Finset Sarkozy.FiveType Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.Labellings
open LayerCycles (Y allowed)
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime]

theorem sum_union_bound {α β : Type} [DecidableEq α] [DecidableEq β] (A : Finset α) (B : α→Finset β)
    (f : β→ℝ) (nn : ∀x,0≤f x) :
    ∑x∈A.biUnion B,f x ≤ ∑i∈A,∑x∈B i,f x := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i V hi ih =>
    rw [biUnion_insert,sum_insert hi]
    have z := sum_union_inter (s₁:=B i) (s₂:=V.biUnion B) (f:=f)
    have nz : 0≤∑x∈ B i ∩ V.biUnion B,f x := sum_nonneg fun x _=>nn x
    linarith only [z,nz,ih]

variable (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (moving : Target.MovingRoot)
    (b : Y p) (hb : Function.Injective (unc b))

include moving in
theorem region_moment (i : I) (d : Bool) (s : J) (t : ZMod p) (ht : t∈region (coord hp h3 W b hb) d s) :
    ∑v∈(region (coord hp h3 W b hb) d s).erase t,(gam (coord hp h3 W b hb i) t v)^2 ≤ 1514/1000 := by
  let ν := coord hp h3 W b hb
  let E := sites d s
  let f := fun v=>(gam (ν i) t v)^2
  let D := fun j : I => (allowed b j.1 j.2).erase t
  have eq : (region ν d s).erase t=E.biUnion D := by
    simp only [region,erase_biUnion]
    apply biUnion_congr rfl
    intro j _;congr 1;ext v
    simp only [mem_filter,mem_univ,true_and]
    exact weight_active hp h3 W b hb j v
  have sub := region_subset ν d s ht
  have each (j : I) : ∑v∈D j,f v≤757/1000 := cell_moment hp h3 W moving b hb i j t sub
  have size : (E.card:ℝ) ≤ 2 := by exact_mod_cast sites_le d s (mem_sets2.mp s.property)
  change ∑v∈(region ν d s).erase t,f v≤_
  rw [eq]
  apply (sum_union_bound E D f (fun v=>sq_nonneg _)).trans
  have h := sum_le_card_nsmul E (fun j=>∑v∈D j,f v) (757/1000:ℝ) (fun j _=>each j)
  rw [nsmul_eq_mul] at h
  linarith only [h,size]

include moving in
theorem region_row (i j : I) (d : Bool) (s : J) (t : ZMod p) (ht : t∈region (coord hp h3 W b hb) d s) :
    ∑v∈region (coord hp h3 W b hb) d s, |gam (coord hp h3 W b hb i) t v*gam (coord hp h3 W b hb j) t v| ≤ 2514/1000 := by
  let ν := coord hp h3 W b hb
  let Ω := region ν d s
  let a := gam (ν i) t
  let c := gam (ν j) t
  have M := region_moment hp h3 W moving b hb i d s t ht
  have N := region_moment hp h3 W moving b hb j d s t ht
  change ∑v∈Ω.erase t,a v^2≤_ at M
  change ∑v∈Ω.erase t,c v^2≤_ at N
  have cross (v : ZMod p) : |a v*c v|≤(a v^2+c v^2)/2 := by
    rw [abs_mul];nlinarith only [sq_nonneg (|a v|-|c v|),sq_abs (a v),sq_abs (c v)]
  have tot := sum_le_sum (s:=Ω.erase t) (fun v _=>cross v)
  rw [←Finset.sum_div,sum_add_distrib] at tot
  have diag : |a t*c t|≤1 := by
    have h := mul_le_mul (gam_self_le_one (ν i) t) (gam_self_le_one (ν j) t) (gam_self_nonneg _ _) (by norm_num)
    rw [abs_of_nonneg (mul_nonneg (gam_self_nonneg _ _) (gam_self_nonneg _ _))]
    exact h.trans_eq (by ring)
  have whole := sum_erase_add Ω (fun v=>|a v*c v|) ht
  change ∑v∈Ω,|a v*c v|≤_
  linarith only [M,N,tot,diag,whole]

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate.Low
