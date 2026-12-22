module

public import Supplement.PhysicalSelectedMiddleMatchingPairVariance

/-! Exact adjoints of the two matching coordinate maps, including their
zero-mean projections, on the emitted half measures. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair.MatchingPair
open Finset Sarkozy.PartV Sarkozy.BlockSpecPaper Sarkozy.FirstStagePaper Sarkozy.CancellationSteps
  Sarkozy.MainAnchor Sarkozy.OpsFeature Sarkozy.Mixing Sarkozy.ClassData

set_option maxRecDepth 6000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

noncomputable def size (b : Blk) : ℝ := Fintype.card (Label b)

private theorem size_ne (b : Blk) : size b ≠ 0 := by
  unfold size
  exact_mod_cast Fintype.card_ne_zero

theorem base_uniform (b : Blk) (f : Label b→ℝ) : base b f=(size b)⁻¹*∑u,f u := by
  unfold base size
  simp only [Fintype.card_pi,Nat.cast_prod,prod_inv_distrib,prodW,unifL,one_div,mul_sum]

noncomputable def contrast (b : Blk) (x u : Label b) : ℝ := (if u=x then size b else 0)-1

theorem contrast_replay (b : Blk) (x : Label b) (f : Label b→ℝ) :
    base b (fun u=>contrast b x u*f u)=f x-base b f := by
  simp only [base_uniform,contrast,sub_mul,one_mul,sum_sub_distrib,mul_sub,ite_mul,zero_mul,
    sum_ite_eq',mem_univ,ite_true]
  rw [←mul_assoc,inv_mul_cancel₀ (size_ne b),one_mul]

theorem contrast_centered (b : Blk) (x : Label b) : base b (contrast b x)=0 := by
  have h := contrast_replay b x (fun _=>1)
  simp only [mul_one,base_uniform,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  change _ = 1-(size b)⁻¹*size b at h
  rw [inv_mul_cancel₀ (size_ne b),sub_self] at h
  simpa only [base_uniform] using h

private def avg {α : Type} [Fintype α] (v f : α→ℝ) := ∑ x,v x*f x

private theorem avg_swap {α β : Type} [Fintype α] [Fintype β] (v : α→ℝ) (w : β→ℝ) (F : α→β→ℝ) :
    avg v (fun x=>avg w (F x))=avg w (fun y=>avg v (fun x=>F x y)) := by
  unfold avg
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  ring

private theorem base_pair_swap (w : Target.Weil) {b c : Blk} (s t : Bool) (d : Blk) (F : Label d→Half b→Half c→ℝ) :
    base d (fun u=>pairE w s t (F u))=pairE w s t (fun x y=>base d (fun u=>F u x y)) := by
  change avg _ (fun u=>avg _ (fun x=>avg _ (F u x)))=avg _ (fun x=>avg _ (fun y=>avg _ (fun u=>F u x y)))
  rw [avg_swap]
  apply congrArg (avg _)
  funext x
  exact avg_swap _ _ _

theorem pair_mul (w : Target.Weil) {b c : Blk} (s t : Bool) (a : ℝ) (F : Half b→Half c→ℝ) :
    pairE w s t (fun x y=>a*F x y)=a*pairE w s t F := by
  unfold pairE
  simp_rw [chart_expectation,E_mul]

theorem pair_sum (w : Target.Weil) {b c : Blk} (s t : Bool) {J : Type} [Fintype J] (F : J→Half b→Half c→ℝ) :
    pairE w s t (fun x y=>∑j,F j x y)=∑j,pairE w s t (F j) := by
  unfold pairE
  simp_rw [chart_expectation,E_sum]

noncomputable def adjoint (w : Target.Weil) {b c : Blk} (s t : Bool) (i j : Fin 3)
    (F : Half b→Half c→ℝ) (u : Label b) (v : Label c) : ℝ :=
  pairE w s t (fun x y=>F x y*(contrast b (chartRead b s i x) u*contrast c (chartRead c t j y) v))

/-- Each adjoint belongs to the mean-zero feature space of both whole blocks. -/
theorem adjoint_centered (w : Target.Weil) {b c : Blk} (s t : Bool) (i j : Fin 3) (F : Half b→Half c→ℝ) :
    (∀ v,base b (fun u=>adjoint w s t i j F u v)=0) ∧ (∀ u,base c (adjoint w s t i j F u)=0) := by
  constructor
  · intro v
    simp only [adjoint,base_pair_swap]
    simp_rw [show ∀ a h k : ℝ,a*(h*k)=(a*k)*h by intros;ring,base_mul,contrast_centered,mul_zero]
    simp only [pairE,halfE,mul_zero,sum_const_zero]
  · intro u
    change base c (fun v=>adjoint w s t i j F u v)=0
    simp only [adjoint,base_pair_swap]
    simp_rw [←mul_assoc,base_mul,contrast_centered,mul_zero]
    simp only [pairE,halfE,mul_zero,sum_const_zero]

noncomputable def labelsE (b c : Blk) (f : Label b→Label c→ℝ) := base b (fun u=>base c (f u))

theorem labels_mul (b c : Blk) (a : ℝ) (f : Label b→Label c→ℝ) :
    labelsE b c (fun u v=>a*f u v)=a*labelsE b c f := by
  unfold labelsE
  simp only [base_mul]

theorem labels_read (w : Target.Weil) {b c : Blk} (s t : Bool) (i j : Fin 3) (f : Label b→Label c→ℝ) :
    pairE w s t (fun x y=>f (chartRead b s i x) (chartRead c t j y))=labelsE b c f := by
  unfold pairE labelsE
  simp_rw [physical_chart_marginal]
  exact physical_chart_marginal w b s i (fun u=>base c (f u))

/-- Actual adjoint identity for arbitrary separately centered whole-label tests. -/
theorem adjoint_replay (w : Target.Weil) {b c : Blk} (s t : Bool) (i j : Fin 3)
    (F : Half b→Half c→ℝ) (g : Label b→Label c→ℝ)
    (hl : ∀ v,base b (fun u=>g u v)=0) (hr : ∀ u,base c (g u)=0) :
    labelsE b c (fun u v=>adjoint w s t i j F u v*g u v)=
      pairE w s t (fun x y=>F x y*g (chartRead b s i x) (chartRead c t j y)) := by
  unfold labelsE adjoint
  have h1 u v : (pairE w s t (fun x y=>F x y*(contrast b (chartRead b s i x) u*contrast c (chartRead c t j y) v)))*g u v=
    pairE w s t (fun x y=>(F x y*contrast b (chartRead b s i x) u)*(contrast c (chartRead c t j y) v*g u v)) := by
    rw [mul_comm,←pair_mul]
    congr 1
    funext x y
    ring
  have h2 x y u : base c (fun v=>(F x y*contrast b (chartRead b s i x) u)*(contrast c (chartRead c t j y) v*g u v))=
    (F x y*contrast b (chartRead b s i x) u)*g u (chartRead c t j y) := by
    rw [base_mul,contrast_replay,hr,sub_zero]
  have h3 x y : base b (fun u=>(F x y*contrast b (chartRead b s i x) u)*g u (chartRead c t j y))=
    F x y*g (chartRead b s i x) (chartRead c t j y) := by
    simp_rw [mul_assoc]
    rw [base_mul,contrast_replay b (chartRead b s i x) (fun u=>g u (chartRead c t j y)),hl,sub_zero]
  simp_rw [h1,base_pair_swap,h2,h3]

end Sarkozy.RecordInduction.Selected.Repair.MatchingPair
