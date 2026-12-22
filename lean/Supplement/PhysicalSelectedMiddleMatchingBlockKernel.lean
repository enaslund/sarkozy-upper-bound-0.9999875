module

public import Supplement.PhysicalSelectedMiddleMatchingSingletonKernel
public import Supplement.PhysicalSelectedMiddleMatchingCharacterRows

/-! The actual matching-block leading form as a signed two-endpoint kernel
on its full product of genuine half-triple marginals. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Matrix Sarkozy.IndexSupport Sarkozy.Mixing Sarkozy.NormBoundsPaper2 Sarkozy.NormBoundsPaper3 Sarkozy.SignedGram Sarkozy.OpsCore
open scoped BigOperators

variable {K : Type} [Fintype K] [DecidableEq K] {X : K→Type} [∀k,Fintype (X k)] [∀k,DecidableEq (X k)]

theorem singleton_sum_kernel (m : ∀k,X k→ℝ) (H : ∀k,X k→X k→ℝ) (h1 : ∀k,∑a,m k a=1)
    (hr : ∀k a,∑b,(m k a*m k b)*H k a b=0) (hc : ∀k b,∑a,(m k a*m k b)*H k a b=0)
    (x₀ : ∀k,X k) (u v : (∀k,X k)→ℝ) :
    singForm m x₀ (fun k f g=>f ⬝ᵥ ((fun a b=>(m k a*m k b)*H k a b) *ᵥ g)) u v=
      ∑x,∑y,u x*v y*(prodW m x*prodW m y)*(∑k,H k (x k) (y k)) := by
  let P : ∀k,Matrix (X k) (X k) ℝ := fun k a b=>(m k a*m k b)*H k a b
  change (∑k,comp1 m x₀ k u ⬝ᵥ (P k*ᵥ comp1 m x₀ k v))=_
  simp_rw [singleton_kernel m P h1 hr hc]
  simp only [dotProduct,Matrix.mulVec,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro k _
  rw [show piKron (liftSite m P k) x y=_ from lift_density m H k x y]
  ring

theorem actual_block_kernel (pr : K→ℕ) [∀k,Fact (pr k).Prime] (hp : ∀k,3 ≤ pr k) (h3 : ∀k,pr k%4=3)
    (u v : (∀k,Triple (pr k))→ℝ) :
    blockLead pr u v=∑x,∑y,u x*v y*(prodW (fun k=>m3 (pr k)) x*prodW (fun k=>m3 (pr k)) y)*
      (∑k,crossKernel (x k) (y k)) := by
  have h : (fun (k : K) (f g : Triple (pr k)→ℝ)=>lead f g)=
      fun k f g=>f ⬝ᵥ (primeLeadMatrix (pr k)*ᵥ g) := by funext k f g;exact lead_dot f g
  unfold blockLead
  rw [h]
  exact singleton_sum_kernel (fun k=>m3 (pr k)) (fun _=>crossKernel) (fun k=>sum_m3 (hp k))
    (fun k=>primeLeadMatrix_row (hp k) (h3 k)) (fun k=>primeLeadMatrix_col (hp k) (h3 k)) (fun _=>((0,0),0)) u v

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
