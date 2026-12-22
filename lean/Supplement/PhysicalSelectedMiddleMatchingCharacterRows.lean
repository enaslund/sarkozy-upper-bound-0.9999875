module

public import Supplement.PhysicalSelectedMiddleMatchingPrimeStar
public import Sarkozy.OpsFeature.Matching
public import Sarkozy.TraceMixing.Paley

/-! The two signed Paley edges have zero rows and columns on the genuine
uniform, injective one-prime matching half-triple law. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Matrix Sarkozy.OpsFeature Sarkozy.NormBoundsPaper3 Sarkozy.NormBoundsPaper2 Sarkozy.JointRows.PaleyGauss

variable {p : ℕ} [Fact p.Prime]

def pick (s : Bool) (x : Triple p) : ZMod p := if s then x.1.2 else x.1.1

theorem m3_assoc (x : Triple p) : m3 p x=wE (x.1.1,x.1.2,x.2) := by
  unfold m3 NormBoundsPaper3.ind3 Inj3 wE
  rw [ZMod.card]
  by_cases h : x.1.1≠x.1.2 ∧ x.2≠x.1.1 ∧ x.2≠x.1.2
  · have h' : x.1.1≠x.1.2 ∧ x.1.1≠x.2 ∧ x.1.2≠x.2 := ⟨h.1,Ne.symm h.2.1,Ne.symm h.2.2⟩
    rw [ite_eq_left h,ite_eq_left h']
  · have h' : ¬(x.1.1≠x.1.2 ∧ x.1.1≠x.2 ∧ x.1.2≠x.2) := fun e=>h ⟨e.1,Ne.symm e.2.1,Ne.symm e.2.2⟩
    rw [ite_eq_right h,ite_eq_right h',zero_div]

private theorem pick_fibre (hp : 3 ≤ p) (s : Bool) (a : ZMod p) :
    (∑z,if pick s z=a then m3 p z else 0)=1/(p:ℝ) := by
  let P (z : ZMod p×ZMod p×ZMod p) := if s then z.2.1 else z.1
  calc _ = ∑z : ZMod p×ZMod p×ZMod p,if P z=a then wE z else 0 := by
         apply Fintype.sum_equiv (Equiv.prodAssoc _ _ _)
         intro x
         unfold pick P
         rw [m3_assoc]
         rfl
       _ = _ := by
         have h3 : (3:ℝ) ≤ Fintype.card (ZMod p) := by rw [ZMod.card];exact_mod_cast hp
         cases s
         · simpa only [P,Bool.false_eq_true,ite_false,ZMod.card] using fiberE0 h3 a
         · simpa only [P,ite_true,ZMod.card] using fiberE1 h3 a

theorem pick_uniform (hp : 3 ≤ p) (s : Bool) (F : ZMod p→ℝ) :
    (∑z,m3 p z*F (pick s z))=(1/(p:ℝ))*∑a,F a := by
  calc _ = ∑a,(∑z,if pick s z=a then m3 p z else 0)*F a := by
         simp only [sum_mul,ite_mul,zero_mul]
         rw [sum_comm]
         apply sum_congr rfl
         intro z _
         simp only [sum_ite_eq,mem_univ,ite_true]
       _ = _ := by simp only [pick_fibre hp,←mul_sum]

noncomputable def crossKernel (x y : Triple p) : ℝ := chC x.1 y.1+chH x.1 y.1

noncomputable def primeLeadMatrix (p : ℕ) [Fact p.Prime] : Matrix (Triple p) (Triple p) ℝ :=
  fun x y=>(m3 p x*m3 p y)*crossKernel x y

private theorem char_sum_zero (h3 : p%4=3) (a : ZMod p) : ∑z,chiR p (z-a)=0 := by
  have h : ringChar (ZMod p)≠2 := by rw [ZMod.ringChar_zmod_n];omega
  unfold chiR
  exact_mod_cast Sarkozy.TraceMixing.sum_chi_shift h a

theorem primeLeadMatrix_row (hp : 3 ≤ p) (h3 : p%4=3) (x : Triple p) : ∑y,primeLeadMatrix p x y=0 := by
  have h (s : Bool) (u : ZMod p) : (∑y,m3 p y*chiR p (pick s y-u))=0 := by
    rw [pick_uniform hp s (fun z=>chiR p (z-u)),char_sum_zero h3,mul_zero]
  have h0 := h false x.1.2
  have h1 := h true x.1.1
  simp only [pick,Bool.false_eq_true,ite_false] at h0
  simp only [pick,ite_true] at h1
  simp only [primeLeadMatrix,crossKernel,chC,chH,mul_assoc,mul_add,←mul_sum,sum_add_distrib,h0,h1,add_zero,mul_zero]

theorem primeLeadMatrix_col (hp : 3 ≤ p) (h3 : p%4=3) (y : Triple p) : ∑x,primeLeadMatrix p x y=0 := by
  have hz (v w : ZMod p) : chiR p (v-w)= -chiR p (w-v) :=
    (congrArg (chiR p) (neg_sub w v).symm).trans (chiR_neg h3 (w-v))
  have ht (x : Triple p) : primeLeadMatrix p x y= -primeLeadMatrix p y x := by
    unfold primeLeadMatrix crossKernel chC chH
    rw [hz y.1.1 x.1.2,hz y.1.2 x.1.1]
    ring
  simp only [ht,sum_neg_distrib,primeLeadMatrix_row hp h3,neg_zero]

theorem lead_dot (u v : Triple p→ℝ) : lead u v=u ⬝ᵥ (primeLeadMatrix p*ᵥ v) := by
  rw [lead_character_form]
  simp only [dotProduct,Matrix.mulVec,primeLeadMatrix,crossKernel,mul_sum]
  exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>by ring

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
