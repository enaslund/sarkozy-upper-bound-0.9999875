module

public import Supplement.SelectedOrdinaryJointAssembly

/-! The correctly coupled matching and folded scalar form at coefficient 164. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Joint
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.JointRows.StarOps
  Sarkozy.JointRows.PaleyGauss
variable {p : ℕ} [Fact p.Prime]

private theorem edge_bound (hp : p≠2) (x : K→ZMod p→ℝ) (support : Operator.Support rowSet x) :
    |edgeForm x|≤96*vectorNrm univ x^2 := by
  let D := fun i j=>edgeR j i
  let w := Operator.mix D x
  have eq (i : K) : (∑j,edgeR i j*ip (μ p) (x i) (paley p (x j)))=ip (μ p) (x i) (paley p (w i)) := by
    simp only [ip,←FiniteLaw.expect_const_mul,←expect_finset_sum]
    apply (μ p).expect_congr;intro t;unfold paley
    simp only [w,Operator.mix,D]
    simp_rw [mul_sum];rw [sum_comm]
    apply sum_congr rfl;intro a _;apply sum_congr rfl;intro j _;ring
  have hr := Operator.norm_mix rowSet univ D (by norm_num : (0:ℝ)≤9216) singleton_rows x support
  rw [show √(9216:ℝ)=96 by norm_num] at hr
  unfold edgeForm
  simp_rw [eq]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (fun i _=> (abs_ip_le (μ p) (x i) (paley p (w i))).trans
    (mul_le_mul_of_nonneg_left (nrm_paley_le_odd hp (w i)) (FiveType.nrm_nonneg _ _)))).trans
  apply (Real.sum_mul_le_sqrt_mul_sqrt univ (fun i=>nrm (μ p) (x i)) (fun i=>nrm (μ p) (w i))).trans
  exact (mul_le_mul_of_nonneg_left hr (show 0≤vectorNrm univ x from Real.sqrt_nonneg _)).trans_eq (by ring)

private theorem scalar_cap : Star.eStar 96 (√(11104:ℝ)) ≤ 164 := by
  unfold Star.eStar
  rw [Real.sq_sqrt (by norm_num)]
  have h : √((96:ℝ)^2+4*11104)≤232 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr ((add_le_add (le_refl (96:ℝ)) h).trans (by norm_num))

private theorem coupled (hp : p≠2) (x : K→ZMod p→ℝ) (y : H→ZMod p→ℝ) (support : Operator.Support rowSet x) :
    |edgeForm x+2*armForm x y|≤164*(vectorNrm univ x^2+vectorNrm armSet y^2) := by
  let s := vectorNrm univ x
  let t := vectorNrm armSet y
  have L := edge_bound hp x support
  have A := Operator.arm_form rowSet armSet armR (by norm_num : 0≤(11104:ℝ)) arm_rows x y support
  change |armForm x y|≤√11104*s*t at A
  have raw := (abs_add_le (edgeForm x) (2*armForm x y)).trans (add_le_add L (show |2*armForm x y|≤2*(√11104*s*t) by
    rw [abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
    exact mul_le_mul_of_nonneg_left A (by norm_num)))
  have M := Star.norm_matrix_two (d:=96) (e:=√11104) (by norm_num) s t s t
  rw [mul_assoc (Star.eStar 96 (√11104)) _ _,Real.mul_self_sqrt (add_nonneg (sq_nonneg s) (sq_nonneg t))] at M
  have last := M.trans (mul_le_mul_of_nonneg_right scalar_cap (add_nonneg (sq_nonneg s) (sq_nonneg t)))
  change |edgeForm x+2*armForm x y|≤164*(s^2+t^2)
  change _≤96*s^2+2*(√11104*s*t) at raw
  linarith only [raw,last]

theorem scalar (h3 : p%4=3) (u v : I→ZMod p→ℝ) (U V : Finset I→ZMod p→ℝ)
    (common : ∀t,∃e o,∀i,i∉active e o → u i t=0 ∧ v i t=0) :
    -(164:ℝ)*(vectorNrm univ u^2+vectorNrm J U^2+vectorNrm univ v^2+vectorNrm J V^2) ≤
      form false u U u U+form false v V v V+2*form true u U v V := by
  have supp : Operator.Support rowSet (pair u v) := by
    intro t
    obtain ⟨e,o,h⟩:=common t
    refine ⟨(e,o),?_⟩
    rintro ⟨d,i⟩ n
    have ni : i∉active e o := by simpa only [rowSet,mem_product,mem_univ,true_and] using n
    cases d
    · exact (h i ni).1
    · exact (h i ni).2
  have s : vectorNrm univ (pair u v)^2=vectorNrm univ u^2+vectorNrm univ v^2 := by
    simp only [vectorNrm_sq,split_sites,pair,Bool.false_eq_true,ite_false,ite_true]
  have a : vectorNrm armSet (pair U V)^2=vectorNrm J U^2+vectorNrm J V^2 := by
    simp only [vectorNrm_sq,split_arms,pair,Bool.false_eq_true,ite_false,ite_true]
  have H := (abs_le.mp (coupled (by omega : p≠2) _ (pair U V) supp)).1
  rw [assembly h3,s,a] at H
  linarith only [H]

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Joint
