module

public import Supplement.SelectedUpperRowEdgeChains
public import Supplement.SelectedUpperRowLayerEdgeSchedule

/-! A two-variable middle density bound for the ordinary layer row.
The charge depends on the two actual frozen degrees at each insertion. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerEdgeWalk
open Finset Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.FiveType Sarkozy.FiveType.TwoCoord Sarkozy.BlockRows Sarkozy.UpperRecords
variable {p : ℕ} [Fact p.Prime]

set_option maxRecDepth 12000 in
private theorem at_step (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (TV : Target.TwoVariable)
    (b : Bool) (k : ℕ) (hk : k<length b) (x : V→ZMod p) :
    let U := (extCount (graph b k) mid x:ℝ)
    let K := (extCount (graph b (k+1)) mid x:ℝ)
    let q := Real.exp ((quote b k:ℝ)/p)
    U≤q*(2*K) ∧ 2*K≤q*U := by
  intro U K q
  let u := (assigned b k).1
  let v := (assigned b k).2
  obtain ⟨fresh,da,db,paid,cap,small,sub⟩ := checked b ⟨k,hk⟩
  have degree_eq (j : V) : nbrCount (graph b k) (EdgeBias.frozen u v) j=degree b k u v j := by
    unfold nbrCount degree
    apply congrArg card
    apply filter_congr
    intro t _
    exact ((prior_iff b k t j).or (prior_iff b k j t)).symm
  have absent : (u,v)∉arcs b k := fun h=>by
    have eq := (prior_iff b k u v).mpr h
    change prior b k u v=false at fresh
    rw [fresh] at eq;cases eq
  have s : EdgeBias.Step 34 (quote b k) (graph b (k+1)) (graph b k) u v :=
    ⟨next b k hk,absent,by simpa only [degree_eq] using And.intro da db,by simpa only [degree_eq] using paid⟩
  have H := EdgeBias.count hp h3 W TV u v s small (by decide) cap mid sub x
  obtain ⟨low,hi⟩ := H
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at low
  exact ⟨low,hi⟩

theorem total : 2*(EdgeBias.spent (quote true) (length true)+EdgeBias.spent (quote false) (length false))=
    79197698 := by decide +kernel

theorem physical_middle (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (TV : Target.TwoVariable)
    (n : TailNonempty p) :
    let E := rowLaw2 (tailFieldLaws p n) .E rfl .L
    let F := rowLaw2 (tailFieldLaws p n) .F rfl .L
    ∀b,(nuOf E).weight b≠0 → Real.exp (-(79197698/(p:ℝ))) ≤ midDens E F b ∧ midDens E F b ≤ Real.exp (79197698/(p:ℝ)) := by
  apply EdgeBias.normalized .L hp W n
  intro x z
  have H := EdgeBias.cancel (p:=p) (fun b k (x : V→ZMod p)=>(extCount (graph b k) mid x:ℝ))
    (fun _ _ _=>Nat.cast_nonneg _) quote length (fun _=>rfl) (at_step hp h3 W TV) x z
  have e : (2:ℝ)*((EdgeBias.spent (quote true) (length true)+EdgeBias.spent (quote false) (length false):ℕ):ℝ)=79197698 := by exact_mod_cast total
  change (extCount (graph true _) mid x:ℝ)*extCount (graph false _) mid z ≤
    Real.exp ((2*((EdgeBias.spent (quote true) (length true)+EdgeBias.spent (quote false) (length false):ℕ):ℝ))/p)*_ at H
  rw [e,physical true,physical false,middle] at H
  exact H

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem prices : ∀k : Fin 310,79197698/( (bandOf k).1:ℚ)≤((entry k).prices true .L).ell := by decide +kernel

theorem selected (k : Fin 310) (lo : (bandOf k).1≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (TV : Target.TwoVariable)
    (n : TailNonempty p) :
    let E := rowLaw2 (tailFieldLaws p n) .E rfl .L
    let F := rowLaw2 (tailFieldLaws p n) .F rfl .L
    ∀ b,(nuOf E).weight b≠0 → Real.exp (-(((entry k).prices true .L).ell:ℝ)) ≤ midDens E F b ∧
      midDens E F b ≤ Real.exp ((entry k).prices true .L).ell := by
  intro E F b hb
  have low : (0:ℝ)<(bandOf k).1 := by exact_mod_cast (by norm_num : 0<10^14).trans_le (RowFoldE.band_prices k).1
  have price := (Rat.cast_le (K:=ℝ)).mpr (prices k)
  push_cast at price
  have bound := (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤79197698) low (show ((bandOf k).1:ℝ)≤p by exact_mod_cast lo)).trans price
  have H := physical_middle ((RowFoldE.band_prices k).1.trans lo) h3 W TV n b hb
  exact ⟨(Real.exp_le_exp.mpr (neg_le_neg bound)).trans H.1,H.2.trans (Real.exp_le_exp.mpr bound)⟩

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerEdgeWalk
