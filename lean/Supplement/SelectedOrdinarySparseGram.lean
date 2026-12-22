module

public import Supplement.SelectedUpperRowOrdinaryLayerWeights

/-! A restricted Gram row bound controls the norm of any pointwise sparse family. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Sparse
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.JointRows.StarOps
variable {Y : Type*}

noncomputable def gram (C : Finset Y) (A : I→Y→ℝ) (i j : I) : ℝ := ∑t∈C,A i t*A j t
noncomputable def mask (C : Finset Y) (A : I→Y→ℝ) (i j : I) : ℝ :=
  if overlap i j then |gram C A i j| else 0

theorem sparse_square (C : Finset Y) (A : I→Y→ℝ) {m : ℝ} (hm : 0≤ m)
    (rows : ∀i,∑j,mask C A i j≤ m) (x : I→ℝ) (hx : ∀i j,¬overlap i j → x i*x j=0) :
    ∑t∈C,(∑i,A i t*x i)^2≤ m*∑i,x i^2 := by
  classical
  have nonneg (i j : I) : 0≤ mask C A i j := by unfold mask;split <;> positivity
  have sym (i j : I) : mask C A i j=mask C A j i := by
    have ov : overlap i j ↔ overlap j i := by unfold overlap;tauto
    simp only [mask,←ov]
    by_cases h : overlap i j
    · simp only [h,ite_true,gram]
      congr 1
      exact sum_congr rfl fun t _=>mul_comm _ _
    · simp only [h,ite_false]
  let z := fun i j=>x i*x j*gram C A i j
  have point (i j : I) : |z i j|≤ mask C A i j*|x i| * |x j| := by
    by_cases e : overlap i j
    · simp only [z,mask,ite_eq_left e,abs_mul];exact le_of_eq (by ring)
    · simp only [z,hx i j e,zero_mul,abs_zero,mask,ite_eq_right e,le_refl]
  have col (j : I) : ∑i,mask C A i j≤ m := (sum_congr rfl fun i _=>sym i j).trans_le (rows j)
  have h := Star.matrix_norms_schur (R:=univ) (C:=univ) z (mask C A) (fun i=>|x i|) (fun i=>|x i|)
    nonneg point hm hm (fun i _=>rows i) (fun j _=>col j)
  rw [Real.sqrt_mul_self hm] at h
  simp only [Influence.vnorm,sq_abs] at h
  rw [mul_assoc,Real.mul_self_sqrt (sum_nonneg (fun i _=>sq_nonneg (x i)))] at h
  have exp (t : Y) : (∑i,A i t*x i)^2=∑i,∑j,x i*x j*(A i t*A j t) := by
    rw [sq,sum_mul_sum];exact sum_congr rfl fun i _=>sum_congr rfl fun j _=>by ring
  have eq : ∑t∈C,(∑i,A i t*x i)^2 = ∑i,∑j,z i j := by
    simp_rw [exp]
    rw [sum_comm]
    apply sum_congr rfl;intro i _
    rw [sum_comm]
    exact sum_congr rfl fun j _=>by simp only [z,gram,mul_sum]
  exact eq.trans_le ((le_abs_self _).trans h)

variable {p : ℕ} [Fact p.Prime]
noncomputable def mix (A : I→Y→ℝ) (u : I→ZMod p→ℝ) (t : Y) (z : ZMod p) : ℝ :=
  ∑ i,A i t*u i z

theorem norm_mix (C : Finset Y) (A : I→Y→ℝ) {m : ℝ} (hm : 0≤ m)
    (rows : ∀i,∑j,mask C A i j≤ m) (u : I→ZMod p→ℝ)
    (hu : ∀i j,¬overlap i j → ∀z,u i z*u j z=0) :
    vectorNrm C (mix A u)≤√m*vectorNrm univ u := by
  let μ := FiniteLaw.uniform (ZMod p)
  have h : (∑t∈C,nrm μ (mix A u t)^2)≤ m*∑i,nrm μ (u i)^2 := by
    simp only [nrm_sq_eq_ip,ip,←expect_finset_sum,←FiniteLaw.expect_const_mul,←sq]
    exact μ.expect_mono fun z=>sparse_square C A hm rows (fun i=>u i z) (fun i j h=>hu i j h z)
  have s := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul hm] at s
  exact s

theorem arm_form (C : Finset Y) (A : I→Y→ℝ) {m : ℝ} (hm : 0≤ m)
    (rows : ∀i,∑j,mask C A i j≤ m) (u : I→ZMod p→ℝ) (v : Y→ZMod p→ℝ)
    (hu : ∀i j,¬overlap i j → ∀z,u i z*u j z=0) :
    let μ := FiniteLaw.uniform (ZMod p)
    |∑i,∑t∈C,A i t*ip μ (u i) (v t)| ≤√m*vectorNrm univ u*vectorNrm C v := by
  intro μ
  have eq (t : Y) : (∑i,A i t*ip μ (u i) (v t))=ip μ (mix A u t) (v t) := by
    simp only [ip,←FiniteLaw.expect_const_mul,←expect_finset_sum]
    apply μ.expect_congr;intro z;simp only [mix,sum_mul]
    exact sum_congr rfl fun i _=>by ring
  rw [sum_comm]
  simp_rw [eq]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (fun t _=>abs_ip_le μ _ _)).trans
  apply (Real.sum_mul_le_sqrt_mul_sqrt C (fun t=>nrm μ (mix A u t)) (fun t=>nrm μ (v t))).trans
  exact mul_le_mul_of_nonneg_right (norm_mix C A hm rows u hu) (Real.sqrt_nonneg _)

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Sparse
