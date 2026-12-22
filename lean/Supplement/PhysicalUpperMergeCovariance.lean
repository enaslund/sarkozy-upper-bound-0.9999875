module

public import Supplement.PhysicalUpperSoftNineTensor
public import Sarkozy.OpsFeature.KernelTensor

/-! A bound on the covariance of a physical prime pair passes to its whole
block with the same maximum constant and the product of the old marginals. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Rename
open Finset Sarkozy.F7Repair Sarkozy.FiveType.Blocks Sarkozy.Cuts Sarkozy.Recentering

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type} [∀ i,Fintype (A i)] [∀ i,DecidableEq (A i)]
variable (P : ∀ i,FiniteLaw (A i × A i)) (m : ∀ i,FiniteLaw (A i))
variable (rows : ∀ i a,mX (P i) a=(m i).weight a ∧ mY (P i) a=(m i).weight a)

noncomputable abbrev blockForm (f g : (∀ i,A i) → ℝ) :=
  (blockLaw P).expect (fun z => f (fun i => (z i).1)*g (fun i => (z i).2))

omit [∀ i,DecidableEq (A i)] in
private theorem expand_blockForm (f g : (∀ i,A i) → ℝ) :
    blockForm P f g=∑ x,∑ y,(∏ i,(P i).weight (x i,y i))*f x*g y := by
  classical
  unfold blockForm FiniteLaw.expect
  rw [←Nine.Strict.pairChart.symm.sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  change (∏ i,(P i).weight (x i,y i))*(f x*g y)=_
  ring

include rows
omit [∀ i,DecidableEq (A i)] in
set_option maxHeartbeats 800000 in
theorem left_marginal (f : (∀ i,A i) → ℝ) :
    blockForm P f (fun _ => 1)=(blockLaw m).expect f := by
  rw [expand_blockForm]
  simp only [mul_one,←sum_mul]
  apply sum_congr rfl
  intro x _
  rw [←Fintype.prod_sum (fun i b => (P i).weight (x i,b))]
  change (∏ i,mX (P i) (x i))*f x=(∏ i,(m i).weight (x i))*f x
  simp only [(rows _ _).1]

set_option maxHeartbeats 800000 in
theorem tensor_covariance {c : ℝ} (c0 : 0≤c) (c1 : c≤1)
    (h : ∀ i f g,(m i).expect f=0 → (m i).expect g=0 →
      |pairForm (P i) Prod.fst Prod.snd f g|≤c*nrm (m i) f*nrm (m i) g) (f g : (∀ i,A i) → ℝ) :
    |blockForm P f g-(blockLaw m).expect f*(blockLaw m).expect g|≤c*nrm (blockLaw m) f*nrm (blockLaw m) g := by
  classical
  let μ := blockLaw m
  let F := center μ f
  let W i (a b : A i) := (P i).weight (a,b)
  have rl i a : ∑ b,W i a b=(m i).weight a := (rows i a).1
  have rr i b : ∑ a,W i a b=(m i).weight b := (rows i b).2
  have hprime i (u v : A i → ℝ) (hu : ∑ a,(∑ b,W i a b)*u a=0) (hv : ∑ b,(∑ a,W i a b)*v b=0) :
      |∑ a,∑ b,W i a b*u a*v b|≤c*(√(∑ a,(∑ b,W i a b)*u a^2)*√(∑ b,(∑ a,W i a b)*v b^2)) := by
    simp only [rl,rr] at hu hv ⊢
    have b := h i u v hu hv
    rw [pairForm_apply,FiniteLaw.expect,Fintype.sum_prod_type] at b
    simp only [←mul_assoc] at b
    rw [Nine.Strict.nrm_sum,Nine.Strict.nrm_sum,←mul_assoc]
    exact b
  have hc := Sarkozy.OpsFeature.kernel_tensor_corr W (fun i a b => (P i).nonneg (a,b))
    (fun i => by simp only [rl,(m i).total,zero_lt_one]) c0 c1 hprime F g
    (by simp only [rl];exact expect_center μ f)
  simp only [rl,rr] at hc
  have hz : |blockForm P F g|≤c*nrm μ F*nrm μ g := by
    rw [expand_blockForm,←Nine.Strict.nrm_sum,←Nine.Strict.nrm_sum]
    rw [mul_assoc];exact hc
  have normal : nrm μ F≤nrm μ f := nrm_center_le μ f
  have transfer := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left normal c0) (Cuts.nrm_nonneg μ g)
  have right : blockForm P (fun _ => 1) g=μ.expect g := by
    rw [expand_blockForm,sum_comm]
    simp only [mul_one,←sum_mul]
    apply sum_congr rfl
    intro y _
    rw [←Fintype.prod_sum (fun i a => (P i).weight (a,y i))]
    change (∏ i,mY (P i) (y i))*g y=(∏ i,(m i).weight (y i))*g y
    simp only [(rows _ _).2]
  have eq : blockForm P F g=blockForm P f g-μ.expect f*μ.expect g := by
    rw [←right]
    unfold blockForm F center
    simp only [sub_mul,FiniteLaw.expect_sub,one_mul]
    rw [FiniteLaw.expect_const_mul]
  exact eq ▸ hz.trans transfer

end Sarkozy.RecordInduction.UpperRepair.Rename
