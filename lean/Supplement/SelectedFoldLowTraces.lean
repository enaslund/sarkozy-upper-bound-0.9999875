module

public import Supplement.SelectedFoldLowCells
public import Supplement.SelectedReservedLowTraces
public import Sarkozy.SecondOrder.Conditional

/-! Three moving-root traces suffice for an off-diagonal pinned two-character sum. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.MatchLow
open Finset Sarkozy.Labellings Sarkozy.Target Sarkozy.SecondOrder
open LayerFold (Flat)
open LayerFold.Joint.Certificate (ch)
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime]

noncomputable def traces (e : ℤ) (a d t v : ZMod p) := (e:ℝ)*tau p {a,t} v+(e:ℝ)*tau p {d,t} v+(e:ℝ)^2*tau p {a,d,t} v

theorem soft_traces (h3 : p%4=3) (e : ℤ) (a d t v : ZMod p) (ad : a≠d) (at' : a≠t)
    (dt : d≠t) (tv : t≠v) :
    ((∑x,(1+e*ch x a)*(1+e*ch x d)*ch x t*ch x v:ℤ):ℝ)= (p:ℝ)*traces e a d t v-1-(e:ℝ)^2 := by
  have p0 : (p:ℝ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have odd : ringChar (ZMod p)≠2 := by rw [ZMod.ringChar_zmod_n];omega
  have pair := two_root odd tv
  change rootSum {t,v} = -1 at pair
  simp [rootSum,tv,map_mul] at pair
  change (∑x,ch x t*ch x v:ℤ)= -1 at pair
  have expansion : (∑x,(1+e*ch x a)*(1+e*ch x d)*ch x t*ch x v:ℤ)=
    (∑x,ch x t*ch x v)+e*(∑x,(ch x a*ch x t)*ch x v)+e*(∑x,(ch x d*ch x t)*ch x v)+
      e^2*(∑x,(ch x a*(ch x d*ch x t))*ch x v) := by
    simp only [mul_sum,←sum_add_distrib]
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
  rw [expansion,pair,traces]
  simp only [Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_one,Int.cast_pow]
  nlinarith only [congrArg ((e:ℝ)*·) (two a at'),congrArg ((e:ℝ)*·) (two d dt),congrArg ((e:ℝ)^2*·) four]

theorem trace_energy (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (moving : MovingRoot)
    (b : Flat p) (hb : Function.Injective b) (s : Bool) (e : ℤ) (pm' : e=1 ∨ e= -1) (a d t : ZMod p)
    (ad : a≠d) (at' : a≠t) (dt : d≠t) :
    ∑v∈Q b s,traces e a d t v^2 ≤ 7554/10000 := by
  let R : Fin 3→Finset (ZMod p) := ![{a,t},{d,t},{a,d,t}]
  let c : Fin 3→ℝ := ![(e:ℝ),(e:ℝ),(e:ℝ)^2]
  have neq01 : ({a,t}:Finset (ZMod p))≠{d,t} := by
    intro e; have z : a∈({a,t}:Finset (ZMod p)) := mem_insert_self _ _
    rw [e] at z;simp [ad,at'] at z
  have neq02 : ({a,t}:Finset (ZMod p))≠{a,d,t} := by
    intro e; have z := congrArg Finset.card e;simp [ad,at',dt] at z
  have neq12 : ({d,t}:Finset (ZMod p))≠{a,d,t} := by
    intro e; have z := congrArg Finset.card e;simp [ad,at',dt] at z
  have rInj : Function.Injective R := by
    intro i j e;fin_cases i <;> fin_cases j <;> simp_all [R]
  let sg : Fin 2→ZMod p := fun _=>(orient s:ZMod p)
  have yInj : Function.Injective (y b s) := hb.comp (site_inj (!s))
  have cardpos : (0:ℝ)<(Q b s).card := by exact_mod_cast (positive hp W hb (site s 0)).card_pos
  have H := moving_root_conditional moving (by omega : p≠2) (by decide : 2≤10) (y b s) yInj sg (M b) R rInj
    (fun i=>by fin_cases i <;> simp [R,ad,at',dt]) (fun i=>by fin_cases i <;> simp [R,ad,at',dt]) c (Q b s) (cell_cond b hb s)
    (positive hp W hb (site s 0))
  have eq (v : ZMod p) : (∑i,c i*tau p (R i) v)=traces e a d t v := by simp [Fin.sum_univ_three,c,R,traces]
  simp only [eq] at H
  have c1 : ∑i,(c i)^2=3 := by rcases pm' with rfl|rfl <;> norm_num [c,Fin.sum_univ_three]
  have c2 : ∑i,|c i|=3 := by rcases pm' with rfl|rfl <;> norm_num [c,Fin.sum_univ_three]
  rw [c1,c2] at H
  norm_num only [Nat.cast_ofNat, Nat.reducePow] at H
  have pp : (0:ℝ)<p := by exact_mod_cast (Fact.out:p.Prime).pos
  have r2 : (√(p:ℝ))⁻¹^2=(p:ℝ)⁻¹ := by rw [inv_pow,Real.sq_sqrt pp.le]
  have rr := RowFoldE.inv_sqrt_le hp
  have small : (3+216000*(√(p:ℝ))⁻¹)/4≤(7554/10000:ℝ) := by linarith only [rr]
  let B0 : ℝ := 3+24000*(1/√(p:ℝ))*9
  change 1/((Q b s).card:ℝ)*(∑v∈Q b s,traces e a d t v^2)≤((p:ℝ)/4/(Q b s).card)*(1/√(p:ℝ))^2*B0 at H
  have eq' : ((p:ℝ)/4/(Q b s).card)*(1/√(p:ℝ))^2*B0=1/(Q b s).card*(B0/4) := by
    rw [div_pow,one_pow,Real.sq_sqrt pp.le];field_simp [cardpos.ne',pp.ne']
  rw [eq'] at H
  apply (le_of_mul_le_mul_left H (by positivity : (0:ℝ)<1/(Q b s).card)).trans
  unfold B0
  rw [one_div]
  linarith only [small]

end Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.MatchLow
