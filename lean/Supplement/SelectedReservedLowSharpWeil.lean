module

public import Supplement.SelectedUpperRowLayerJointReservedTail

/-! The constant terms from the degree-two and degree-four even sums cancel.
The remaining three signed traces have magnitude at most two square roots each. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
open Finset Sarkozy.Labellings
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime]

theorem double_sharp (h3 : p%4=3) (W : WeilBound (ZMod p))
    (a d u v : ZMod p) (ad : a≠d) (au : a≠u) (av : a≠v)
    (du : d≠u) (dv : d≠v) (uv : u≠v) :
    |((∑ x,(1+ch x a)*(1-ch x d)*ch x u*ch x v:ℤ):ℝ)|≤6*√(p:ℝ) := by
  have odd : ringChar (ZMod p)≠2 := by rw [ZMod.ringChar_zmod_n];omega
  have t2 := two_root odd uv
  have t3a := W ({a,u,v}:Finset (ZMod p)) (by simp)
  have t3d := W ({d,u,v}:Finset (ZMod p)) (by simp)
  have sz : ({a,d,u,v}:Finset (ZMod p)).card=4 := by simp [ad,au,av,du,dv,uv]
  have t4 := weil_even W (S:=({a,d,u,v}:Finset (ZMod p))) (by rw [sz];decide) (by omega)
  simp [rootSum,map_mul,ad,au,av,du,dv,uv,ZMod.card] at t2 t3a t3d t4
  have e : (∑x,(1+ch x a)*(1-ch x d)*ch x u*ch x v:ℤ) =
    (∑x,ch x u*ch x v)+(∑x,ch x a*(ch x u*ch x v))-(∑x,ch x d*(ch x u*ch x v))-
      (∑x,ch x a*(ch x d*(ch x u*ch x v))) := by
    rw [←sum_add_distrib,←sum_sub_distrib,←sum_sub_distrib]
    exact sum_congr rfl fun x _=>by ring
  change (∑x,ch x u*ch x v:ℤ)= -1 at t2
  rw [e,t2]
  push_cast
  change |∑x,(ch x a:ℝ)*((ch x u:ℝ)*(ch x v:ℝ))|≤_ at t3a
  change |∑x,(ch x d:ℝ)*((ch x u:ℝ)*(ch x v:ℝ))|≤_ at t3d
  change |(∑x,(ch x a:ℝ)*((ch x d:ℝ)*((ch x u:ℝ)*(ch x v:ℝ))))+1|≤_ at t4
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp t3a).1,(abs_le.mp t3a).2,(abs_le.mp t3d).1,(abs_le.mp t3d).2,(abs_le.mp t4).1,(abs_le.mp t4).2]

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
