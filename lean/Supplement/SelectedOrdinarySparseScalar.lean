module

public import Supplement.SelectedOrdinarySparseRows

/-! The physical ordinary-L matching and folded star forms have scalar prices 84 and 174. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.JointRows.StarOps
  Sarkozy.JointRows.PaleyGauss
open Sparse
variable {p : ℕ} [Fact p.Prime]

private theorem edge_form (hp : p≠2) (d : Bool) (u v : I→ZMod p→ℝ)
    (hv : ∀i j,¬overlap i j → ∀t,v i t*v j t=0) :
    let μ := FiniteLaw.uniform (ZMod p)
    |∑i,∑j,dR d i j*ip μ (u i) (paley p (v j))|≤√(edgeCap d:ℝ)*vectorNrm univ u*vectorNrm univ v := by
  intro μ
  let D := fun i j=>dR d j i
  let w := Sparse.mix D v
  have eq (i : I) : (∑j,dR d i j*ip μ (u i) (paley p (v j)))=ip μ (u i) (paley p (w i)) := by
    simp only [ip,←FiniteLaw.expect_const_mul,←expect_finset_sum]
    apply μ.expect_congr;intro t;unfold paley
    simp only [w,Sparse.mix,D]
    simp_rw [mul_sum];rw [sum_comm]
    apply sum_congr rfl;intro a _;apply sum_congr rfl;intro j _;ring
  have val : (0:ℝ)≤edgeCap d := by cases d <;> norm_num [edgeCap]
  have hr := norm_mix univ D val (edge_rows d) v hv
  simp_rw [eq]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (fun i _=> (abs_ip_le μ (u i) (paley p (w i))).trans
    (mul_le_mul_of_nonneg_left (nrm_paley_le_odd hp (w i)) (FiveType.nrm_nonneg _ _)))).trans
  apply (Real.sum_mul_le_sqrt_mul_sqrt univ (fun i=>nrm μ (u i)) (fun i=>nrm μ (w i))).trans
  exact (mul_le_mul_of_nonneg_left hr (show 0≤vectorNrm univ u from Real.sqrt_nonneg _)).trans_eq (by ring)

omit [Fact p.Prime] in
private theorem scalar_cap (d : Bool) : Star.eStar (√(edgeCap d:ℝ)) (√(armCap d:ℝ))≤
    (if d then 174 else 84:ℝ) := by
  cases d
  · unfold Star.eStar
    norm_num only [edgeCap,armCap,Bool.false_eq_true,ite_false,Int.cast_ofNat,Real.sq_sqrt (by norm_num : 0≤(2048:ℝ)),
      Real.sq_sqrt (by norm_num : 0≤(3232:ℝ))]
    have a : √(2048:ℝ)≤91/2 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
    have b : √((2048:ℝ)+4*3232)≤245/2 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
    linarith only [a,b]
  · unfold Star.eStar
    norm_num only [edgeCap,armCap,ite_true,Int.cast_ofNat,Real.sq_sqrt (by norm_num : 0≤(7168:ℝ)),
      Real.sq_sqrt (by norm_num : 0≤(15488:ℝ))]
    have a : √(7168:ℝ)≤85 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
    have b : √(69120:ℝ)≤263 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
    linarith only [a,b]

theorem scalar_at_gram (h3 : p%4=3) (d : Bool) (u v : I→ZMod p→ℝ) (U V : Finset I→ZMod p→ℝ)
    (hu : ∀i j,¬overlap i j → ∀t,u i t*u j t=0) (hv : ∀i j,¬overlap i j → ∀t,v i t*v j t=0) :
    |mForm (dR d) J (aR p d) J (bR d) u U v V| ≤ Star.eStar (√(edgeCap d:ℝ)) (√(armCap d:ℝ))*
      Real.sqrt (vectorNrm univ u^2+vectorNrm J U^2)*Real.sqrt (vectorNrm univ v^2+vectorNrm J V^2) := by
  let μ := FiniteLaw.uniform (ZMod p)
  have pos : (0:ℝ)≤armCap d := by cases d <;> norm_num [armCap]
  have edges := edge_form (by omega : p≠2) d u v hv
  have left := arm_form J (aR p d) pos (arm_rows false d _ (a_major h3 d)) u V hu
  have right := arm_form J (bR d) pos (arm_rows true d _ (b_major d)) v U hv
  change |∑i,∑T∈J,bR d i T*ip μ (v i) (U T)|≤_ at right
  simp_rw [ip_comm' μ (v _) (U _)] at right
  let E := ∑i,∑j,dR d i j*ip μ (u i) (paley p (v j))
  let A := ∑i,∑T∈J,aR p d i T*ip μ (u i) (V T)
  let B := ∑i,∑T∈J,bR d i T*ip μ (U T) (v i)
  change |E|≤_ at edges
  change |A|≤_ at left
  change |B|≤_ at right
  have H : |E+A+B|≤√(edgeCap d:ℝ)*vectorNrm univ u*vectorNrm univ v+
      √(armCap d:ℝ)*(vectorNrm univ u*vectorNrm J V+vectorNrm J U*vectorNrm univ v) := by
    have h:= (abs_add_le (E+A) B).trans (add_le_add (abs_add_le E A) (le_refl |B|))
    nlinarith only [h,edges,left,right]
  exact H.trans (Star.norm_matrix_two (Real.sqrt_nonneg _) _ _ _ _)

theorem scalar (h3 : p%4=3) (d : Bool) (u v : I→ZMod p→ℝ) (U V : Finset I→ZMod p→ℝ)
    (hu : ∀i j,¬overlap i j → ∀t,u i t*u j t=0) (hv : ∀i j,¬overlap i j → ∀t,v i t*v j t=0) :
    |mForm (dR d) J (aR p d) J (bR d) u U v V| ≤ (if d then (174:ℝ) else 84)*
      Real.sqrt (vectorNrm univ u^2+vectorNrm J U^2)*Real.sqrt (vectorNrm univ v^2+vectorNrm J V^2) := by
  apply (scalar_at_gram h3 d u v U V hu hv).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (scalar_cap d) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer
