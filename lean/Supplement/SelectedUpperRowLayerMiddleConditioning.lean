module

public import Supplement.SelectedUpperRowLayerMiddleCells

/-! The loss in the signed column mean under injectivity is quadratic
in 1/√p by the verified variance and the exact indicator variance. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Middle
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.PartV Sarkozy.Labellings Sarkozy.ExtractionK Sarkozy.JointRows
open Sarkozy.Peyre
open LayerCycles (Y M)
open Marginal (sites diff)
variable {p : ℕ} [Fact p.Prime]

private theorem centered_indicator {X : Type*} [Fintype X] (μ : FiniteLaw X) (I : X→Prop) :
    nrm μ (fun x=>ind I x-prob μ I)^2=prob μ I*(1-prob μ I) := by
  let P := prob μ I
  rw [←ip_self_eq]
  unfold ip
  have eq (x) : (ind I x-P)*(ind I x-P)=ind I x-(2*P)*ind I x+P^2 := by
    nlinarith only [Cuts.ind_sq I x]
  change μ.expect (fun x=>(ind I x-P)*(ind I x-P))=P*(1-P)
  simp_rw [eq]
  rw [FiniteLaw.expect_add,FiniteLaw.expect_sub,FiniteLaw.expect_const_mul,FiniteLaw.expect_const]
  change P-2*P*P+P^2=P*(1-P)
  ring

private theorem conditioned_mean {X : Type*} [Fintype X] (μ : FiniteLaw X) (I : X→Prop)
    (h : 0<prob μ I) (f : X→ℝ) (c : ℝ) :
    |(Peyre.condLaw μ I h).expect f-μ.expect f| ≤
      nrm μ (fun x=>ind I x-prob μ I)*nrm μ (fun x=>f x-c)/prob μ I := by
  let P := prob μ I
  have eq : (Peyre.condLaw μ I h).expect f-μ.expect f=
      ip μ (fun x=>ind I x-P) (fun x=>f x-c)/P := by
    rw [cond_expect,sub_eq_iff_eq_add,div_eq_iff h.ne',add_mul,div_mul_cancel₀ _ h.ne']
    unfold ip
    have e (x) : (ind I x-P)*(f x-c)=(ind I x*f x-c*ind I x)-(P*f x)+P*c := by ring
    simp_rw [e]
    rw [FiniteLaw.expect_add,FiniteLaw.expect_sub,FiniteLaw.expect_sub,FiniteLaw.expect_const_mul,FiniteLaw.expect_const_mul,FiniteLaw.expect_const]
    change μ.expect (fun x=>ind I x*f x)=(μ.expect (fun x=>ind I x*f x)-c*P-P*μ.expect f+P*c)+μ.expect f*P
    ring
  rw [eq,abs_div,abs_of_pos h]
  exact div_le_div_of_nonneg_right (abs_ip_le ..) h.le

variable (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (hb : Function.Injective (unc b))

theorem condition_diff :
    let ν := sites hp h3 W b hb
    |(flatRef hp h3 W b hb).expect (diff ν)-(blockLaw ν).expect (diff ν)| ≤ 340/(p:ℝ) := by
  intro ν
  let lam := blockLaw ν
  let μ := flatRef hp h3 W b hb
  let I : Flat p→Prop := Function.Injective
  let P := prob lam I
  let r := (√(p:ℝ))⁻¹
  have p0 : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have loss : 1-61/(p:ℝ)≤P := by
    have atoms (j : Fin 6) (t : ZMod p) : (ν j).weight t ≤ (4001/1000)/Fintype.card (ZMod p) := by
      rw [ZMod.card]
      exact LayerCycles.coord_density hp h3 W b hb (order.symm j).1 (order.symm j).2 t
    have H := Cuts.prob_injective_ge ν atoms
    rw [show (Fintype.card (Fin 6)).choose 2=15 by decide,ZMod.card] at H
    apply le_trans _ H
    push_cast
    simp only [div_eq_mul_inv]
    linarith only [inv_nonneg.mpr p0.le]
  have P1 : P≤1 := Cuts.prob_le_one' lam I
  have Plow : 99/100≤P := by
    have q : 61/(p:ℝ)≤1/100 := (div_le_iff₀ p0).mpr (by linarith only [show (10:ℝ)^14≤p by exact_mod_cast hp])
    linarith only [q,loss]
  have P0 : 0<P := (by norm_num : (0:ℝ)<99/100).trans_le Plow
  have eq : μ=Peyre.condLaw lam I P0 := by
    apply FiniteLaw.ext
    intro x
    let A := fun j=>LayerCycles.allowed b (order.symm j).1 (order.symm j).2
    have fs : S b=Coll.strictSet A := by ext z;simp only [S,mem_pinLab,Coll.strictSet,mem_filter,mem_univ,true_and,cell b hb];rfl
    rw [show μ.weight x=_ from flat_weight hp h3 W b hb x,show (Peyre.condLaw lam I P0).weight x=_ from Coll.strict_product_weight A
      (fun j=>LayerCycles.allowed_pos hp h3 W b hb (order.symm j).1 (order.symm j).2) P0 x]
    change (if x∈S b then ((S b).card:ℝ)⁻¹ else 0)=_
    rw [fs]
  have scale : (p:ℝ)⁻¹=r^2 := by rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg p)]
  have r0 : 0≤r := by positivity
  let a := fun x=>ind I x-P
  have indnorm : nrm lam a≤8*r := by
    have sq := centered_indicator lam I
    change nrm lam a^2=P*(1-P) at sq
    have pos := sub_nonneg.mpr P1
    have bound := mul_le_mul_of_nonneg_right P1 pos
    rw [div_eq_mul_inv,scale] at loss
    nlinarith only [loss,bound,sq,FiveType.nrm_nonneg lam a,r0,sq_nonneg r]
  obtain ⟨c,F⟩ := Marginal.product_bound hp h3 W b hb
  have e := conditioned_mean lam I P0 (diff ν) c
  change |μ.expect (diff ν)-lam.expect (diff ν)|≤_
  rw [eq]
  apply e.trans
  rw [div_le_iff₀ P0]
  have coeff := mul_le_mul indnorm F (FiveType.nrm_nonneg ..) (by positivity)
  change nrm lam a*nrm lam (fun x=>diff ν x-c)≤8*r*(42*r) at coeff
  rw [div_eq_mul_inv,scale]
  change nrm lam a*nrm lam (fun x=>diff ν x-c)≤340*r^2*P
  nlinarith only [coeff,mul_le_mul_of_nonneg_left Plow (sq_nonneg r)]

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Middle
