module

public import Supplement.SelectedUpperRowLayerJointBessel

/-! Four signed Weil counts control the two-character covariance on the
two-pin cell after only the excluded middle vertices are removed. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.JointRows.StarOps
  Sarkozy.JointRows.PaleyGauss Sarkozy.Labellings
open LayerCycles (Y M Site edge prev next)
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime]

def ch (x v : ZMod p) : ℤ := quadraticChar (ZMod p) (x-v)

theorem double_soft (W : WeilBound (ZMod p)) (v : Fin 4→ZMod p) (hv : Function.Injective v) :
    |((∑x,(1+ch x (v 0))*(1-ch x (v 1))*ch x (v 2)*ch x (v 3):ℤ):ℝ)|≤10*√(p:ℝ)+7 := by
  let H := fun (s t : ℤ)=>∑x,(1+ch x (v 0))*(1-ch x (v 1))*(1+s*ch x (v 2))*(1+t*ch x (v 3))
  have bounds (s t : ℤ) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) : |(H s t:ℝ)-p|≤10*√(p:ℝ)+7 := by
    have a := soft_count_bound W v hv (![1,-1,s,t]) (fun i=>by fin_cases i <;> simp_all)
    norm_num [H,ch,gradedA,gradedB,ZMod.card,Fin.prod_univ_four,sub_eq_add_neg] at a ⊢
    exact a
  let B := ∑x,(1+ch x (v 0))*(1-ch x (v 1))*ch x (v 2)*ch x (v 3)
  have exact4 : 4*B = H 1 1-H 1 (-1)-H (-1) 1+H (-1) (-1) := by
    simp only [B,H,mul_sum,←sum_sub_distrib,←sum_add_distrib]
    exact sum_congr rfl fun x _=>by ring
  have er : 4*(B:ℝ)=(H 1 1:ℝ)-(H 1 (-1):ℝ)-(H (-1) 1:ℝ)+(H (-1) (-1):ℝ) := by exact_mod_cast exact4
  have bpp := abs_le.mp (bounds 1 1 (Or.inl rfl) (Or.inl rfl))
  have bpm := abs_le.mp (bounds 1 (-1) (Or.inl rfl) (Or.inr rfl))
  have bmp := abs_le.mp (bounds (-1) 1 (Or.inr rfl) (Or.inl rfl))
  have bmm := abs_le.mp (bounds (-1) (-1) (Or.inr rfl) (Or.inr rfl))
  change |(B:ℝ)|≤_
  apply abs_le.mpr;constructor <;> linarith only [er,bpp.1,bpp.2,bpm.1,bpm.2,bmp.1,bmp.2,bmm.1,bmm.2]

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
