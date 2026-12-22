module

public import Supplement.SelectedOrdinaryPrincipalOperators

/-! Centering every coordinate of a nonempty support is an orthogonal
projection of the uncentered product. It kills scalar moving-trace corrections. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Principal
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.JointRows Sarkozy.JointRows.StarOps
open Sarkozy.JointRows.PaleyGauss (chiR)
variable {p : ℕ} [Fact p.Prime]

theorem projected_atom (ν : I→FiniteLaw (ZMod p)) {T : Finset I} (f : Flat p→ℝ) (exactF : Star.ExactSupport ν T f)
    (t : ZMod p) :
    ip (blockLaw ν) f (fun x=>∏i∈T,chiR p (t-x i))=ip (blockLaw ν) f (fun x=>∏i∈T,phi (ν i) t (x i)) := by
  let e (U : Finset I) (x : Flat p) := (∏i∈U,phi (ν i) t (x i))*∏i∈T\U,mchi (ν i) t
  have expand (x : Flat p) : (∏i∈T,chiR p (t-x i))=∑U∈T.powerset,e U x := by
    rw [←prod_add];apply prod_congr rfl;intro i _;unfold phi;ring
  have ip_sum : ip (blockLaw ν) f (fun x=>∑U∈T.powerset,e U x)=∑U∈T.powerset,ip (blockLaw ν) f (e U) := by
    unfold ip; simp only [mul_sum,expect_finset_sum]
  rw [show (fun x:Flat p=>∏i∈T,chiR p (t-x i))=(fun x=>∑U∈T.powerset,e U x) from funext expand,ip_sum,
    sum_eq_single T]
  · simp [e]
  · intro U h ne
    obtain ⟨i,hi,no⟩:=not_subset.mp (fun sub=>ne (Subset.antisymm (mem_powerset.mp h) sub))
    apply absent_ip ν i hi f exactF
    intro x v
    dsimp only [e]
    congr 1
    apply prod_congr rfl;intro j hj
    rw [Function.update_of_ne (show j≠i by rintro rfl;exact no hj)]
  · exact fun n=>False.elim (n (mem_powerset.mpr (Subset.rfl)))

theorem dual_expect (ν : I→FiniteLaw (ZMod p)) (h : Flat p→ℝ) (g : ZMod p→ℝ) (L : ZMod p→Flat p→ℝ) :
    ip (blockLaw ν) h (fun x=>(FiniteLaw.uniform (ZMod p)).expect (fun t=>g t*L t x))=
    (FiniteLaw.uniform (ZMod p)).expect (fun t=>g t * ip (blockLaw ν) h (L t)) := by
  unfold ip
  simp only [←FiniteLaw.expect_const_mul]
  rw [expect_swap]
  apply FiniteLaw.expect_congr;intro t
  apply FiniteLaw.expect_congr;intro x;ring

theorem norm_projected (ν : I→FiniteLaw (ZMod p)) {T : Finset I} (ne : T.Nonempty) (g : ZMod p→ℝ) (c : ℝ) :
    nrm (blockLaw ν) (wOp ν T g)≤nrm (blockLaw ν) (fun x=>uncentered T g x+c) := by
  let μ := blockLaw ν
  let F := wOp ν T g
  have ex : Star.ExactSupport ν T F := wOp_exactSupport .. 
  have ip0 : ip μ F (fun _=>c)=0 := absent_ip ν ne.choose ne.choose_spec F ex _ (fun _ _=>rfl)
  have proj : ip μ F (uncentered T g)=ip μ F F := by
    change ip (blockLaw ν) F (fun x=>_) = ip (blockLaw ν) F (fun x=>(FiniteLaw.uniform (ZMod p)).expect (fun t=>g t*∏i∈T,phi (ν i) t (x i)))
    unfold uncentered
    rw [dual_expect,dual_expect]
    exact FiniteLaw.expect_congr _ (fun t=>congrArg (g t*·) (projected_atom ν F ex t))
  have hip : ip μ F (fun x=>uncentered T g x+c)=nrm μ F^2 := by
    rw [show ip μ F (fun x=>uncentered T g x+c)=ip μ F (uncentered T g)+ip μ F (fun _=>c) by
      unfold ip;simp only [mul_add,FiniteLaw.expect_add],ip0,add_zero,proj,ip_self_eq]
  have H := abs_ip_le μ F (fun x=>uncentered T g x+c)
  rw [hip,abs_of_nonneg (sq_nonneg _),sq] at H
  by_cases z : nrm μ F=0
  · change nrm μ F≤_;rw [z];exact FiveType.nrm_nonneg _ _
  exact (mul_le_mul_iff_right₀ (lt_of_le_of_ne (FiveType.nrm_nonneg ..) (Ne.symm z))).mp H

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Principal
