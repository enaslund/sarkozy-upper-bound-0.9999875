module

public import Supplement.PhysicalSelectedMiddleMatchingBlockStar

/-! Reconstruct singleton sector forms as kernels on the full product of the
actual half marginals. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Matrix Sarkozy.IndexSupport Sarkozy.Mixing Sarkozy.NormBoundsPaper2 Sarkozy.SignedGram Sarkozy.OpsCore
open scoped BigOperators

variable {K : Type} [Fintype K] [DecidableEq K] {X : K→Type} [∀k,Fintype (X k)] [∀k,DecidableEq (X k)]

def pedestal {Y : Type} (m : Y→ℝ) : Matrix Y Y ℝ := fun x y=>m x*m y

noncomputable def liftSite (m : ∀k,X k→ℝ) (P : ∀k,Matrix (X k) (X k) ℝ) (i k : K) : Matrix (X k) (X k) ℝ :=
  if k=i then P k else pedestal (m k)

private theorem site_right (m : ∀k,X k→ℝ) (P : ∀k,Matrix (X k) (X k) ℝ) (h1 : ∀k,∑u,m k u=1)
    (h0 : ∀k x,∑y,P k x y=0) (i : K) : piKron (liftSite m P i)*SP m (sing i)=piKron (liftSite m P i) := by
  unfold SP
  rw [piKron_mul]
  apply congrArg piKron
  funext k
  by_cases he : k=i
  · subst k
    simp only [liftSite,sing,decide_true,ite_true,wProj,Bool.false_eq_true,ite_false,Matrix.mul_sub,Matrix.mul_one]
    suffices P i*avgMatrix (m i)=0 by rw [this,sub_zero]
    ext x y
    simp only [Matrix.mul_apply,avgMatrix,←sum_mul,h0,zero_mul,Matrix.zero_apply]
  · simp only [liftSite,sing,decide_eq_false_iff_not.mpr he,ite_eq_right he,wProj,Bool.false_eq_true,ite_false]
    ext x y
    simp only [Matrix.mul_apply,pedestal,avgMatrix,←sum_mul,←mul_sum,h1,mul_one]

private theorem site_left (m : ∀k,X k→ℝ) (P : ∀k,Matrix (X k) (X k) ℝ) (h1 : ∀k,∑u,m k u=1)
    (h0 : ∀k y,∑x,P k x y=0) (i : K) : (SP m (sing i))ᵀ*piKron (liftSite m P i)=piKron (liftSite m P i) := by
  have ht : (fun k=>(liftSite m P i k)ᵀ)=liftSite m (fun k=>(P k)ᵀ) i := by
    funext k
    by_cases he : k=i
    · simp only [liftSite,ite_eq_left he]
    · ext x y
      simp only [liftSite,ite_eq_right he,Matrix.transpose_apply,pedestal,mul_comm]
  have h := site_right m (fun k=>(P k)ᵀ) h1 h0 i
  rw [←ht,←piKron_transpose] at h
  simpa only [Matrix.transpose_mul,Matrix.transpose_transpose] using congrArg Matrix.transpose h

omit [∀k,DecidableEq (X k)] in
private theorem dot_inc (m : ∀k,X k→ℝ) (P : ∀k,Matrix (X k) (X k) ℝ) (h1 : ∀k,∑u,m k u=1)
    (i : K) (f g : X i→ℝ) : (fun x=>f (x i)) ⬝ᵥ (piKron (liftSite m P i)*ᵥ fun y=>g (y i))=f ⬝ᵥ (P i*ᵥ g) := by
  have e1 : (fun x : ∀k,X k=>f (x i))=fun x=>∏k,SignedGram.single i f k (x k) := funext fun x=>(prod_single i f x).symm
  have e2 : (fun y : ∀k,X k=>g (y i))=fun y=>∏k,SignedGram.single i g k (y k) := funext fun y=>(prod_single i g y).symm
  rw [e1,e2,dot_piKron_prod]
  rw [prod_eq_single i]
  · simp only [SignedGram.single,Function.update_self,liftSite,ite_true]
  · intro k _ hk
    simp only [SignedGram.single,Function.update_of_ne hk,liftSite,ite_eq_right hk,Matrix.mulVec,dotProduct,pedestal,
      mul_one,one_mul,←mul_sum,h1]
  · simp

/-- Singleton projection can be removed on both sides of a signed local
kernel with zero row and column mass, once the inactive coordinates each
carry their independent halves. -/
theorem singleton_kernel (m : ∀k,X k→ℝ) (P : ∀k,Matrix (X k) (X k) ℝ) (h1 : ∀k,∑u,m k u=1)
    (hr : ∀k x,∑y,P k x y=0) (hc : ∀k y,∑x,P k x y=0) (i : K) (x₀ : ∀k,X k) (u v : (∀k,X k)→ℝ) :
    comp1 m x₀ i u ⬝ᵥ (P i*ᵥ comp1 m x₀ i v)=u ⬝ᵥ (piKron (liftSite m P i)*ᵥ v) := by
  let S := SP m (sing i)
  let M := piKron (liftSite m P i)
  have hpr (z : (∀k,X k)→ℝ) : S*ᵥ z=fun x=>comp1 m x₀ i z (x i) := SP_single_eq (sing i) (sing_filter i) x₀ z
  calc _ = (S*ᵥ u) ⬝ᵥ (M*ᵥ (S*ᵥ v)) := by rw [hpr,hpr];exact (dot_inc m P h1 i _ _).symm
       _ = u ⬝ᵥ (M*ᵥ v) := by
         rw [Matrix.mulVec_mulVec,show M*S=M from site_right m P h1 hr i,dotProduct_comm (S*ᵥ u),
           Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,Matrix.mulVec_mulVec,show Sᵀ*M=M from site_left m P h1 hc i,dotProduct_comm]

omit [∀k,Fintype (X k)] [∀k,DecidableEq (X k)] in
/-- Full kernel of a local factor which has density `χ` relative to its two
independent halves. -/
theorem lift_density (m : ∀k,X k→ℝ) (H : ∀k,X k→X k→ℝ) (i : K) (x y : ∀k,X k) :
    piKron (liftSite m (fun k a b=>(m k a*m k b)*H k a b) i) x y=prodW m x*prodW m y*H i (x i) (y i) := by
  have eq k : liftSite m (fun k a b=>(m k a*m k b)*H k a b) i k (x k) (y k)=
    (m k (x k)*m k (y k))*(if k=i then H k (x k) (y k) else 1) := by
    by_cases hk : k=i
    · have h : liftSite m (fun k a b=>(m k a*m k b)*H k a b) i k=(fun a b=>(m k a*m k b)*H k a b) := ite_eq_left hk
      rw [h,ite_eq_left hk]
    · have h : liftSite m (fun k a b=>(m k a*m k b)*H k a b) i k=pedestal (m k) := ite_eq_right hk
      rw [h,ite_eq_right hk,mul_one]
      rfl
  simp only [piKron_apply,eq,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true,prodW]

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
