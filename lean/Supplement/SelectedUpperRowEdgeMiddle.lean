module

public import Supplement.SelectedUpperRowEdgeChains
public import Supplement.SelectedUpperRowEdgeSchedule

/-! The full ordinary fold middle density by twenty two-vertex comparisons.
The common graph's count cancels before the global normalization. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.EdgeWalk
open Finset Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.FiveType Sarkozy.FiveType.Blocks
  Sarkozy.BlockRows Sarkozy.UpperRecords Sarkozy.FiveType.TwoCoord Sarkozy.BlockInputs
variable {p : ℕ} [Fact p.Prime]

private theorem at_step (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (TV : Target.TwoVariable)
    (b : Bool) (k : ℕ) (hk : k<length b) (x : V→ZMod p) :
    let u := (extCount (graph b k) mid x:ℝ)
    let v := (extCount (graph b (k+1)) mid x:ℝ)
    let q := Real.exp (1500/(p:ℝ))
    u≤q*(2*v) ∧ 2*v≤q*u := by
  intro U Vv q
  let u := (assigned b k).1
  let v := (assigned b k).2
  obtain ⟨edge,fresh,d1,d2,ds,small,sub⟩ := checked b ⟨k,hk⟩
  have eq (j : V) : nbrCount (graph b k) (EdgeBias.frozen u v) j=degree b k u v j := by
    unfold nbrCount degree
    congr 1
  have paid : 100*EdgeBias.best 16 (degree b k u v u) (degree b k u v v)≤98*1500 := by
    have H := EdgeBias.fold_budget ⟨degree b k u v u,Nat.lt_succ_of_le d1⟩ ⟨degree b k u v v,Nat.lt_succ_of_le d2⟩ ds
    change EdgeBias.cost 16 (degree b k u v u) (degree b k u v v)≤1350 at H
    have L := Nat.min_le_left (EdgeBias.cost 16 (degree b k u v u) (degree b k u v v)) (EdgeBias.cost 16 (degree b k u v v) (degree b k u v u))
    unfold EdgeBias.best
    omega
  have s : EdgeBias.Step 16 1500 (graph b (k+1)) (graph b k) u v := ⟨edge,fresh,by simpa only [eq] using And.intro (d1.trans (by decide : 5≤9)) (d2.trans (by decide : 5≤9)),by simpa only [eq] using paid⟩
  obtain ⟨low,hi⟩ := EdgeBias.count hp h3 W TV u v s small (by decide) (by decide) mid sub x
  refine ⟨?_,hi⟩
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at low
  exact low

theorem physical_middle (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (TV : Target.TwoVariable)
    (n : TailNonempty p) :
    let E := rowLaw2 (tailFieldLaws p n) .E rfl .F
    let F := rowLaw2 (tailFieldLaws p n) .F rfl .F
    ∀b,(nuOf E).weight b≠0 → Real.exp (-(60000/(p:ℝ))) ≤ midDens E F b ∧ midDens E F b ≤ Real.exp (60000/(p:ℝ)) := by
  apply EdgeBias.normalized .F hp W n
  intro x z
  let quote : Bool→ℕ→ℕ := fun _ _=>1500
  have H := EdgeBias.cancel (p:=p) (fun b k (x : V→ZMod p)=>(extCount (graph b k) mid x:ℝ))
    (fun _ _ _=>Nat.cast_nonneg _) quote length (fun _=>rfl) (at_step hp h3 W TV) x z
  have total : 2*(EdgeBias.spent (quote true) (length true)+EdgeBias.spent (quote false) (length false))=60000 :=
    by decide +kernel
  have e : (2:ℝ)*((EdgeBias.spent (quote true) (length true)+EdgeBias.spent (quote false) (length false):ℕ):ℝ)=60000 := by exact_mod_cast total
  change (extCount (graph true _) mid x:ℝ)*extCount (graph false _) mid z ≤
    Real.exp ((2*((EdgeBias.spent (quote true) (length true)+EdgeBias.spent (quote false) (length false):ℕ):ℝ))/p)*_ at H
  rw [e,physical true,physical false,middle] at H
  exact H

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem prices : ∀k : Fin 310,(60000:ℚ)/(bandOf k).1 ≤ ((entry k).prices true .F).ell := by decide +kernel

theorem selected (k : Fin 310) (lo : (bandOf k).1≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (TV : Target.TwoVariable)
    (n : TailNonempty p) :
    let E := rowLaw2 (tailFieldLaws p n) .E rfl .F
    let F := rowLaw2 (tailFieldLaws p n) .F rfl .F
    ∀ b,(nuOf E).weight b≠0 → Real.exp (-(((entry k).prices true .F).ell:ℝ)) ≤ midDens E F b ∧
      midDens E F b ≤ Real.exp ((entry k).prices true .F).ell := by
  intro E F b hb
  have low : (0:ℝ)<(bandOf k).1 := by exact_mod_cast (by norm_num : 0<10^14).trans_le (RowFoldE.band_prices k).1
  have price := (Rat.cast_le (K:=ℝ)).mpr (prices k)
  push_cast at price
  have bound := (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤60000) low (show ((bandOf k).1:ℝ)≤p by exact_mod_cast lo)).trans price
  have H := physical_middle ((RowFoldE.band_prices k).1.trans lo) h3 W TV n b hb
  exact ⟨(Real.exp_le_exp.mpr (neg_le_neg bound)).trans H.1,H.2.trans (Real.exp_le_exp.mpr bound)⟩

end Sarkozy.RecordInduction.UpperPrime.JointRows.EdgeWalk
