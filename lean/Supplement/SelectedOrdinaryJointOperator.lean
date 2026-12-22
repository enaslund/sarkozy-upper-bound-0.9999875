module

public import Supplement.SelectedOrdinaryJointCells

/-! Schur on the actual point-dependent common support, for arbitrary finite source and target types. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Joint.Operator
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.JointRows.StarOps
variable {X Y Z : Type*} [Fintype X] [DecidableEq X]

noncomputable def gram (C : Finset Y) (A : X→Y→ℝ) (i j : X) : ℝ := ∑t∈C,A i t*A j t

theorem square (C : Finset Y) (A : X→Y→ℝ) {m : ℝ} (hm : 0≤ m) (R : Finset X)
    (rows : ∀ i∈R,∑j∈R,|gram C A i j| ≤ m)
    (x : X→ℝ) (supp : ∀i,i∉R → x i=0) :
    ∑t∈C,(∑i,A i t*x i)^2≤ m*∑i,x i^2 := by
  classical
  let Q := fun i j:X=>if i∈R ∧ j∈R then |gram C A i j| else 0
  let z := fun i j=>x i*x j*gram C A i j
  have nonneg (i j : X) : 0≤Q i j := by dsimp only [Q];split <;> positivity
  have sym (i j : X) : Q i j=Q j i := by
    have eq : gram C A i j=gram C A j i := sum_congr rfl fun _ _=>mul_comm _ _
    by_cases a : i∈R <;> by_cases b : j∈R <;> simp [Q,a,b,eq]
  have point (i j : X) : |z i j|≤Q i j * |x i| * |x j| := by
    by_cases u : i∈R <;> by_cases v : j∈R
    · simp only [z,Q,u,v,and_self,ite_true,abs_mul];exact le_of_eq (by ring)
    · simp [z,Q,v,supp j v]
    · simp [z,Q,u,supp i u]
    · simp [z,Q,u,supp i u]
  have row (i : X) : ∑j,Q i j ≤ m := by
    by_cases hi : i∈R
    · simpa only [Q,hi,true_and,←sum_filter,filter_mem_eq_inter,univ_inter] using rows i hi
    · simpa only [Q,hi,false_and,ite_false,sum_const_zero] using hm
  have col (j : X) : ∑i,Q i j≤ m := (sum_congr rfl fun i _=>sym i j).trans_le (row j)
  have h := Star.matrix_norms_schur (R:=univ) (C:=univ) z Q (fun i=>|x i|) (fun i=>|x i|)
    nonneg point hm hm (fun i _=>row i) (fun j _=>col j)
  rw [Real.sqrt_mul_self hm] at h
  simp only [Influence.vnorm,sq_abs] at h
  rw [mul_assoc,Real.mul_self_sqrt (sum_nonneg (fun i _=>sq_nonneg (x i)))] at h
  have expand (t : Y) : (∑i,A i t*x i)^2=∑i,∑j,x i*x j*(A i t*A j t) := by
    rw [sq,sum_mul_sum];exact sum_congr rfl fun i _=>sum_congr rfl fun j _=>by ring
  have eq : ∑t∈C,(∑i,A i t*x i)^2 = ∑i,∑j,z i j := by
    simp_rw [expand]
    rw [sum_comm]
    apply sum_congr rfl;intro i _
    rw [sum_comm]
    exact sum_congr rfl fun j _=>by simp only [z,gram,mul_sum]
  exact eq.trans_le ((le_abs_self _).trans h)

variable {p : ℕ} [Fact p.Prime]
noncomputable def mix (A : X→Y→ℝ) (u : X→ZMod p→ℝ) (t : Y) (z : ZMod p) : ℝ :=
  ∑ i,A i t*u i z

def Support (R : Z→Finset X) (u : X→ZMod p→ℝ) := ∀z,∃q,∀i,i∉R q → u i z=0
def Rows (R : Z→Finset X) (C : Finset Y) (A : X→Y→ℝ) (m : ℝ) := ∀q i,i∈R q → ∑j∈R q,|gram C A i j|≤ m

theorem norm_mix (R : Z→Finset X) (C : Finset Y) (A : X→Y→ℝ) {m : ℝ} (hm : 0≤ m)
    (rows : Rows R C A m) (u : X→ZMod p→ℝ) (hu : Support R u) :
    vectorNrm C (mix A u)≤√m*vectorNrm univ u := by
  let μ := FiniteLaw.uniform (ZMod p)
  have h : (∑t∈C,nrm μ (mix A u t)^2)≤ m*∑i,nrm μ (u i)^2 := by
    simp only [nrm_sq_eq_ip,ip,←expect_finset_sum,←FiniteLaw.expect_const_mul,←sq]
    apply μ.expect_mono
    intro z
    obtain ⟨q,supp⟩:=hu z
    exact square C A hm (R q) (rows q) (fun i=>u i z) supp
  have s := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul hm] at s
  exact s

theorem arm_form (R : Z→Finset X) (C : Finset Y) (A : X→Y→ℝ) {m : ℝ} (hm : 0≤ m)
    (rows : Rows R C A m) (u : X→ZMod p→ℝ) (v : Y→ZMod p→ℝ) (hu : Support R u) :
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
  exact mul_le_mul_of_nonneg_right (norm_mix R C A hm rows u hu) (Real.sqrt_nonneg _)

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Joint.Operator
