module

public import Supplement.SelectedUpperRowLayerCycleRaw
public import Supplement.SelectedUpperRowLayerCycleEnclosure
public import Sarkozy.PartVLaws.TailSchur

/-! The six-edge raw kernel has mass and both one-sided first moments
within 100/√p of the constant, under its true pinned reference. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerCycles
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.ExtractionK Sarkozy.Labellings
variable {p : ℕ} [Fact p.Prime]
variable (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
  (hb : Function.Injective (fun v : Fin 2×Fin 3=>b v.1 v.2)) (t : Fin 2)

open Classical in
theorem row_product (x : T p) (hx : Row b t x) :
    (ref hp h3 W b hb t).expect (Coll.rawKer sign x) =
    ∏ j, (4*((options b t x j).card:ℝ)/(allowed b t j).card) := by
  let E := Fintype.piFinset (options b t x)
  let A := rows b t
  have mem (y : T p) : y ∈ E ↔ Row b t y ∧ Void x y ∧ Link x y := by
    change y∈Fintype.piFinset _ ↔ _
    rw [Fintype.mem_piFinset,←options_iff b t x y hx]
    simp [Part,hx]
  have atom (y : T p) : (ref hp h3 W b hb t).weight y*Coll.rawKer sign x y =
      (if y ∈ E then 64/(A.card:ℝ) else 0) := by
    simp only [ref_uniform,rows_iff,Coll.rawKer_indicator _ signs,compatible_iff,mem,
      show (Coll.pairSet sign).card=6 by decide,show (2:ℝ)^6=64 by norm_num]
    dsimp only [A]
    split_ifs <;> simp_all [div_eq_mul_inv,mul_comm]
  unfold FiniteLaw.expect
  simp only [atom,←sum_filter,sum_const,nsmul_eq_mul,filter_mem_eq_inter,univ_inter]
  simp only [A,E,rows,Fintype.card_piFinset,Nat.cast_prod,prod_div_distrib,prod_mul_distrib,
    prod_const,card_univ,Fintype.card_fin]
  ring

theorem raw_row (x : T p) (hx : Row b t x) :
    |(ref hp h3 W b hb t).expect (Coll.rawKer sign x)-1|≤100*(√(p:ℝ))⁻¹ := by
  let r := (√(p:ℝ))⁻¹
  let z (j : Fin 3) := 4*((options b t x j).card:ℝ)/(allowed b t j).card
  have sq (i) : 1-20*r ≤ z i ∧ z i ≤ 1+20*r := option_ratio hp h3 W b hb t x hx i
  have hr : r≤1/10000000 := RowFoldE.inv_sqrt_le hp
  have rp : 0≤r := by dsimp only [r];positivity
  have lo : 0≤1-20*r := by linarith
  have l := prod_le_prod₀ (s:=univ) (f:=fun _ : Fin 3=>1-20*r) (g:=z) (fun _ _=>lo) (fun i _=>(sq i).1)
  have u := prod_le_prod₀ (s:=univ) (f:=z) (g:=fun _ : Fin 3=>1+20*r)
    (fun i _=>lo.trans (sq i).1) (fun i _=>(sq i).2)
  simp only [prod_const,card_univ,Fintype.card_fin] at l u
  have r2 := mul_le_mul_of_nonneg_right hr rp
  have r3 := mul_le_mul_of_nonneg_right hr (sq_nonneg r)
  rw [row_product hp h3 W b hb t x hx]
  change |(∏ j,z j)-1|≤100*r
  apply abs_le.mpr
  constructor <;> nlinarith only [l,u,r2,r3,sq_nonneg r,pow_nonneg rp 3,rp]

theorem row_of_weight {x : T p} (H : (ref hp h3 W b hb t).weight x≠0) : Row b t x := by
  apply (rows_iff b t x).mp
  by_contra hx
  exact H (by rw [ref_uniform,ite_eq_right hx])

theorem first_moments :
    let μ := ref hp h3 W b hb t
    let K := Coll.rawKer (F:=ZMod p) sign
    let d := 100*(√(p:ℝ))⁻¹
    |RowsA.mass μ K-1|≤d ∧ nrm μ (cen μ (kone μ K))≤d ∧ nrm μ (cen μ (kone' μ K))≤d := by
  intro μ K d
  have hp0 : 0≤d := by dsimp only [d]; positivity
  have L := Sarkozy.PartVLaws.nrm_le_of_abs_le μ (fun x=>kone μ K x-1) hp0
    (fun x hx=>raw_row hp h3 W b hb t x (row_of_weight hp h3 W b hb t hx))
  have R := Sarkozy.PartVLaws.nrm_le_of_abs_le μ (fun x=>kone' μ K x-1) hp0 (fun x hx=>by
    change |μ.expect (fun y=>Coll.rawKer sign y x)-1|≤d
    rw [show (fun y=>Coll.rawKer sign y x)=Coll.rawKer sign x from funext (fun y=>raw_swap y x)]
    exact raw_row hp h3 W b hb t x (row_of_weight hp h3 W b hb t hx))
  have centered (f : T p→ℝ) : nrm μ (cen μ f)≤nrm μ (fun x=>f x-1) := by
    have eq : cen μ f=cen μ (fun x=>f x-1) := by funext x; simp only [cen,FiniteLaw.expect_sub,FiniteLaw.expect_const]; ring
    rw [eq]; exact RowsA.nrm_cen_le _ _
  refine ⟨?_,(centered _).trans L,(centered _).trans R⟩
  rw [RowsA.mass,kf_one_one,←μ.expect_const 1,←FiniteLaw.expect_sub]
  exact (Cuts.abs_expect_le_nrm μ _).trans L

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerCycles
