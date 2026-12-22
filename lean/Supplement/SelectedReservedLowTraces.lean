module

public import Supplement.SelectedReservedLowArms
public import Sarkozy.SecondOrder.Conditional

/-! Three moving-root traces suffice for an off-diagonal pinned two-character sum. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
open Finset Sarkozy.Labellings Sarkozy.Target Sarkozy.SecondOrder
open LayerCycles (Y M allowed prev next Site edge)
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime]

noncomputable def traces (a d t v : ZMod p) := tau p {a,t} v-tau p {d,t} v-tau p {a,d,t} v

theorem soft_traces (h3 : p%4=3) (a d t v : ZMod p) (ad : a≠d) (at' : a≠t)
    (dt : d≠t) (tv : t≠v) :
    ((∑x,(1+ch x a)*(1-ch x d)*ch x t*ch x v:ℤ):ℝ)=(p:ℝ)*traces a d t v := by
  have p0 : (p:ℝ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have odd : ringChar (ZMod p)≠2 := by rw [ZMod.ringChar_zmod_n];omega
  have pair := two_root odd tv
  change rootSum {t,v} = -1 at pair
  simp [rootSum,tv,map_mul] at pair
  change (∑x,ch x t*ch x v:ℤ)= -1 at pair
  have expansion : (∑x,(1+ch x a)*(1-ch x d)*ch x t*ch x v:ℤ)=
    (∑x,ch x t*ch x v)+(∑x,(ch x a*ch x t)*ch x v)-(∑x,(ch x d*ch x t)*ch x v)-
      (∑x,(ch x a*(ch x d*ch x t))*ch x v) := by
    rw [←sum_add_distrib,←sum_sub_distrib,←sum_sub_distrib]
    exact sum_congr rfl fun _ _=>by ring
  have two (z : ZMod p) (zt : z≠t) : (p:ℝ)*tau p {z,t} v = ((∑x,(ch x z*ch x t)*ch x v:ℤ):ℝ) := by
    have f (x : ZMod p) : quadraticChar (ZMod p) ((∏i∈({z,t}:Finset (ZMod p)),(x-i))*(x-v))=(ch x z*ch x t)*ch x v := by
      rw [Finset.prod_insert (by simpa using zt),prod_singleton,map_mul,map_mul];rfl
    unfold tau
    rw [←mul_assoc,mul_one_div_cancel p0,one_mul]
    simp only [f,card_pair zt,ite_eq_right (by decide : ¬Odd 2),add_zero]
  have four : (p:ℝ)*tau p {a,d,t} v = ((∑x,(ch x a*(ch x d*ch x t))*ch x v:ℤ):ℝ)+1 := by
    have f (x : ZMod p) : quadraticChar (ZMod p) ((∏i∈({a,d,t}:Finset (ZMod p)),(x-i))*(x-v))=(ch x a*(ch x d*ch x t))*ch x v := by
      rw [Finset.prod_insert (by simp [ad,at']),Finset.prod_insert (by simpa using dt),prod_singleton,map_mul,map_mul,map_mul];rfl
    have card : ({a,d,t}:Finset (ZMod p)).card=3 := by simp [ad,at',dt]
    unfold tau
    rw [←mul_assoc,mul_one_div_cancel p0,one_mul]
    simp only [f,card,ite_eq_left (by decide : Odd 3)]
  rw [expansion,pair,traces,mul_sub,mul_sub,two a at',two d dt,four]
  push_cast;ring

theorem trace_energy (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (moving : MovingRoot)
    (b : Y p) (hb : Function.Injective (unc b)) (h : I) (a d t : ZMod p)
    (ad : a≠d) (at' : a≠t) (dt : d≠t) :
    ∑v∈allowed b h.1 h.2,traces a d t v^2 ≤ 7554/10000 := by
  classical
  let R : Fin 3→Finset (ZMod p) := ![{a,t},{d,t},{a,d,t}]
  let c : Fin 3→ℝ := ![1,-1,-1]
  have neq01 : ({a,t}:Finset (ZMod p))≠{d,t} := by
    intro e; have z : a∈({a,t}:Finset (ZMod p)) := mem_insert_self _ _
    rw [e] at z;simp [ad,at'] at z
  have neq02 : ({a,t}:Finset (ZMod p))≠{a,d,t} := by
    intro e; have z := congrArg Finset.card e;simp [ad,at',dt] at z
  have neq12 : ({d,t}:Finset (ZMod p))≠{a,d,t} := by
    intro e; have z := congrArg Finset.card e;simp [ad,at',dt] at z
  have rInj : Function.Injective R := by
    intro i j e;fin_cases i <;> fin_cases j <;> simp_all [R]
  let y : Fin 2→ZMod p := ![b h.1 (prev h.2),b h.1 (next h.2)]
  let sg : Fin 2→ZMod p := ![1,-1]
  have yy : b h.1 (prev h.2)≠b h.1 (next h.2) := fun e=>(by decide : ∀j:Fin 3,prev j≠next j) h.2 (congrArg Prod.snd (@hb (h.1,prev h.2) (h.1,next h.2) e))
  have yInj : Function.Injective y := by intro i j e;fin_cases i <;> fin_cases j <;> simp_all [y]
  let Q := allowed b h.1 h.2
  have qEq : Q=univ.filter (fun x=>x∉M b ∧ ∀j,quadraticChar (ZMod p) (sg j*(x-y j))=1) := by
    ext x
    simp only [Q,allowed,mem_filter,mem_univ,true_and,Site,edge]
    constructor
    · rintro ⟨hx,h1,h2⟩;refine ⟨hx,?_⟩;intro j;fin_cases j
      · simpa [sg,y] using h1
      · change quadraticChar (ZMod p) ((-1)*(x-b h.1 (next h.2)))=1
        rw [show ((-1:ZMod p)*(x-b h.1 (next h.2)))=b h.1 (next h.2)-x from (neg_one_mul _).trans (neg_sub _ _)];exact h2
    · rintro ⟨hx,hh⟩;refine ⟨hx,by simpa [sg,y] using hh 0,?_⟩
      have z := hh 1
      change quadraticChar (ZMod p) ((-1)*(x-b h.1 (next h.2)))=1 at z
      rw [show ((-1:ZMod p)*(x-b h.1 (next h.2)))=b h.1 (next h.2)-x from (neg_one_mul _).trans (neg_sub _ _)] at z;exact z
  have cardpos : (0:ℝ)<Q.card := by exact_mod_cast (LayerCycles.allowed_pos hp h3 W b hb h.1 h.2).card_pos
  have H := moving_root_conditional moving (by omega : p≠2) (by decide : 2≤10) y yInj sg (M b) R rInj
    (fun i=>by fin_cases i <;> simp [R,ad,at',dt]) (fun i=>by fin_cases i <;> simp [R,ad,at',dt]) c Q qEq
    (LayerCycles.allowed_pos hp h3 W b hb h.1 h.2)
  have eq (v : ZMod p) : (∑i,c i*tau p (R i) v)=traces a d t v := by simp [Fin.sum_univ_three,c,R,traces];ring
  simp only [eq] at H
  norm_num [c,Fin.sum_univ_three] at H
  have pp : (0:ℝ)<p := by exact_mod_cast (Fact.out:p.Prime).pos
  have r2 : (√(p:ℝ))⁻¹^2=(p:ℝ)⁻¹ := by rw [inv_pow,Real.sq_sqrt pp.le]
  have rr := RowFoldE.inv_sqrt_le hp
  have small : (3+216000*(√(p:ℝ))⁻¹)/4≤(7554/10000:ℝ) := by linarith only [rr]
  apply le_trans _ small
  field_simp [cardpos.ne',pp.ne',(Real.sqrt_pos.mpr pp).ne'] at H ⊢
  nlinarith only [H,Real.sq_sqrt pp.le]

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
