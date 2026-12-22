module

public import Supplement.PhysicalSelectedMiddleMatchingExteriorLaw

/-! A two-site tensor of actual signed slot measures in the ordinary product
label type, linear in both inputs and preserving the native cut bracket. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Sarkozy.TheoremC Sarkozy.EnvelopeSteps

set_option maxRecDepth 8192
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

noncomputable def binary (P : SlotMeasure A) (Q : SlotMeasure B) : SlotMeasure (A×B) :=
  pushFunctional (tensorLaw (pairLaws P Q)) (fun z v=>(z v true,z v false))

private def boolSplit : (∀j,Slot→pairFam A B j) ≃ (Slot→A)×(Slot→B) where
  toFun z := (z true,z false)
  invFun z := fun j=>by cases j;exact z.2;exact z.1
  left_inv z := by funext j;cases j <;> rfl
  right_inv _ := rfl

theorem binary_apply (P : SlotMeasure A) (Q : SlotMeasure B) (F : (Slot→A×B)→ℝ) :
    binary P Q F=P (fun x=>Q (fun y=>F (fun v=>(x v,y v)))) := by
  change tensorLaw (pairLaws P Q) (fun z=>F (fun v=>(z v true,z v false)))=_
  rw [tensorLaw_pairLaws_apply]
  have h (x : Slot→A) : Q (fun y=>F (fun v=>(x v,y v)))=∑y,lawDensity Q y*F (fun v=>(x v,y v)) := linearFunctional_density Q _
  have e (G : (Slot→A)→ℝ) : P G=∑x,lawDensity P x*G x := linearFunctional_density P G
  rw [e]
  simp only [h,mul_sum]
  calc _ = ∑z : (Slot→A)×(Slot→B),(lawDensity P z.1*lawDensity Q z.2)*F (fun v=>(z.1 v,z.2 v)) :=
         Fintype.sum_equiv boolSplit _ _ (fun _=>rfl)
       _ = _ := by simp only [Fintype.sum_prod_type,mul_assoc]

theorem binary_add_left (P R : SlotMeasure A) (Q : SlotMeasure B) :
    binary (P+R) Q=binary P Q+binary R Q := by
  apply LinearMap.ext
  intro F
  simp only [binary_apply,LinearMap.add_apply]

theorem binary_add_right (P : SlotMeasure A) (Q R : SlotMeasure B) :
    binary P (Q+R)=binary P Q+binary P R := by
  apply LinearMap.ext
  intro F
  simp only [binary_apply,LinearMap.add_apply]
  exact P.map_add _ _

theorem binary_smul_left (a : ℝ) (P : SlotMeasure A) (Q : SlotMeasure B) :
    binary (a • P) Q=a • binary P Q := by
  apply LinearMap.ext
  intro F
  simp only [binary_apply,LinearMap.smul_apply,smul_eq_mul]

theorem binary_smul_right (a : ℝ) (P : SlotMeasure A) (Q : SlotMeasure B) :
    binary P (a • Q)=a • binary P Q := by
  apply LinearMap.ext
  intro F
  simp only [binary_apply,LinearMap.smul_apply,smul_eq_mul]
  exact P.map_smul a _

theorem binary_bracket {P₁ P₂ P₃ : SlotMeasure A} {Q₁ Q₂ Q₃ : SlotMeasure B}
    (hp : reservedCut.Bracket P₁ P₂ P₃) (hq : reservedCut.Bracket Q₁ Q₂ Q₃) :
    reservedCut.Bracket (binary P₁ Q₁) (binary P₂ Q₂) (binary P₃ Q₃) := by
  let X (j : Bool) := pairFam A B j
  have h j : reservedCut.Bracket (pairLaws P₁ Q₁ j) (pairLaws P₂ Q₂ j) (pairLaws P₃ Q₃ j) := by
    cases j
    · exact hq
    · exact hp
  have ht:=ReflectionCut.Bracket.tensor h
  let lift (F : (reservedCut.Half→A×B)→ℝ) (z : reservedCut.Half→∀j,X j) := F (fun v=>(z v true,z v false))
  constructor
  · exact ⟨fun F G=>ht.left_positive.symmetric (lift F) (lift G),fun F=>ht.left_positive.nonneg (lift F)⟩
  · exact ⟨fun F G=>ht.right_positive.symmetric (lift F) (lift G),fun F=>ht.right_positive.nonneg (lift F)⟩
  · exact fun F G=>ht.nonneg (lift F) (lift G)

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
