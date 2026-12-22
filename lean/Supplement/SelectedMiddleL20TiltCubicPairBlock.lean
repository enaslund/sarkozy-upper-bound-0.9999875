module

public import Supplement.SelectedMiddleL20TiltCubicPairCoordinates

/-! On the physical active frame the difference of the two cubic matrices is
exactly the three pair entries, including their factor of one third. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber.ActiveFrame
open Finset Sarkozy.L20Cap Sarkozy.Labellings Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.PositiveRoots
open scoped ComplexConjugate
variable {p : ℕ} [Fact p.Prime]

private theorem diff_matrix (i j : Both) :
    realMatrix 1 i j=realMatrix 0 i j+(matchEntry i j : ℝ)/3 ∧
    imagMatrix 1 i j=imagMatrix 0 i j := by
  simp [realMatrix,imagMatrix,Mlam,pair_entry,Complex.mul_re]
  ring

private theorem ip_change (u v h : ZMod p→ℂ) (a b d : ℝ) :
    ip u (fun x => ((a+d:ℝ):ℂ)*v x+(b:ℂ)*h x) -
      ip u (fun x => (a:ℂ)*v x+(b:ℂ)*h x) = (d:ℂ)*ip u v := by
  unfold ip
  push_cast
  rw [←mul_sub,←sum_sub_distrib]
  rw [mul_left_comm]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl (fun x _=>by ring)

theorem pair_block (u : Both→ZMod p→ℂ) :
    StarMatrix.blockForm (realMatrix 1) (imagMatrix 1) u u -
      StarMatrix.blockForm (realMatrix 0) (imagMatrix 0) u u=pairPart u := by
  unfold StarMatrix.blockForm
  rw [←sum_sub_distrib]
  simp_rw [←sum_sub_distrib, (diff_matrix _ _).1,(diff_matrix _ _).2,ip_change]
  have castEntry (i j : Both) : ((matchEntry i j:ℝ):ℂ)=
      (if i=ac ∧ j=ca then 1 else 0)+(if i=ca ∧ j=ac then 1 else 0)+(if i=bb ∧ j=bb then 1 else 0) := by
    unfold matchEntry; split_ifs <;> norm_num
  have sel (x y i j : Both) : ((if i=x ∧ j=y then 1 else 0):ℂ)/3*ip (u i) (u j)=
      (if i=x then (if j=y then ip (u i) (u j)/3 else 0) else 0) := by
    by_cases a : i=x <;> by_cases b : j=y <;> simp [a,b,div_eq_mul_inv,mul_comm]
  unfold pairPart
  simp only [Complex.ofReal_div,Complex.ofReal_ofNat,castEntry,add_div,add_mul,sum_add_distrib,sel]
  simp [sum_ite_irrel]


theorem module_pair (hn : (injLabellings (ZMod p) G6).Nonempty) [Nonempty (CoreT (ZMod p))]
    [Nonempty (PairT (ZMod p))] (u : CoreT (ZMod p)→ℝ) (v : PairT (ZMod p)→ℝ) :
    moduleForm hn 1 u v-moduleForm hn 0 u v=rp p*(pairPart (joint hn u v)).re := by
  unfold moduleForm
  rw [←mul_sub,←Complex.sub_re,pair_block]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber.ActiveFrame
