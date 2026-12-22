module

public import Supplement.PhysicalSelectedMiddleMatchingBinaryLaw
public import Sarkozy.EnvelopeSteps.Regroup

/-! Reading two distinct labelled coordinates of a physical tensor as the
ordinary product, with explicit transports for the dependent label family. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Sarkozy.TheoremC Sarkozy.EnvelopeSteps

set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {J : Type} [DecidableEq J]
def firstTwo (a b : J) : {j // j∈({a,b} : Finset J)} := ⟨a,by simp⟩
def secondTwo (a b : J) : {j // j∈({a,b} : Finset J)} := ⟨b,by simp⟩

def fillTwo (X : J→Type) (a b : J) (x : X a×X b) (j : {j // j∈({a,b} : Finset J)}) : X j.1 :=
  if h : j.1=a then h.symm ▸ x.1 else
    (show j.1=b from (show j.1=a ∨ j.1=b by simpa only [mem_insert,mem_singleton] using j.2).resolve_left h).symm ▸ x.2

theorem fill_first (X : J→Type) (a b : J) (x : X a×X b) : fillTwo X a b x (firstTwo a b)=x.1 := by
  simp [fillTwo,firstTwo]

theorem fill_second (X : J→Type) (a b : J) (hab : a≠b) (x : X a×X b) : fillTwo X a b x (secondTwo a b)=x.2 := by
  simp [fillTwo,secondTwo,hab.symm]

def twoLabels (X : J→Type) (a b : J) (hab : a≠b) : (∀ j : {j // j∈({a,b} : Finset J)},X j.1) ≃ X a×X b where
  toFun z := (z (firstTwo a b),z (secondTwo a b))
  invFun := fillTwo X a b
  left_inv z := by
    funext ⟨j,hj⟩
    rcases (show j=a ∨ j=b by simpa only [mem_insert,mem_singleton] using hj) with rfl|rfl
    · exact fill_first X _ _ _
    · exact fill_second X _ _ hab _
  right_inv z := Prod.ext (fill_first X _ _ _) (fill_second X _ _ hab _)

def twoIndices (a b : J) (hab : a≠b) : Bool ≃ {j // j∈({a,b} : Finset J)} where
  toFun k := if k then firstTwo a b else secondTwo a b
  invFun j := decide (j.1=a)
  left_inv k := by cases k <;> simp [firstTwo,secondTwo,hab.symm]
  right_inv j := by
    rcases j with ⟨j,hj⟩
    rcases (show j=a ∨ j=b by simpa only [mem_insert,mem_singleton] using hj) with rfl|rfl
    · simp [firstTwo]
    · simp [secondTwo,hab.symm]

variable {X : J→Type} [∀j,Fintype (X j)] [∀j,DecidableEq (X j)]

theorem inside_two (a b : J) (hab : a≠b) (K : ∀j,SlotMeasure (X j)) (F : (Slot→InLabel (X:=X) {a,b})→ℝ) :
    tensorLaw (fun j : {j // j∈({a,b}:Finset J)}=>K j.1) F=
    binary (K a) (K b) (fun z=>F (fun v=>fillTwo X a b (z v))) := by
  rw [binary_apply,linearFunctional_density (K a)]
  have hy (x : Slot→X a) : (K b) (fun y=>F (fun v=>fillTwo X a b (x v,y v)))=∑y,lawDensity (K b) y*F (fun v=>fillTwo X a b (x v,y v)) := linearFunctional_density _ _
  simp only [hy]
  change _=∑x,lawDensity (K a) x*∑y,lawDensity (K b) y*F (fun v=>fillTwo X a b (x v,y v))
  rw [show (∑x,lawDensity (K a) x*∑y,lawDensity (K b) y*F (fun v=>fillTwo X a b (x v,y v)))=
      ∑z : (Slot→X a)×(Slot→X b),(lawDensity (K a) z.1*lawDensity (K b) z.2)*F (fun v=>fillTwo X a b (z.1 v,z.2 v)) by
    simp only [Fintype.sum_prod_type,mul_sum,mul_assoc]]
  unfold tensorLaw
  apply Fintype.sum_equiv (twoLabels (fun j=>Slot→X j) a b hab)
  intro y
  have prod : (∏ j : {j // j∈({a,b}:Finset J)},lawDensity (K j.1) (y j))=
      lawDensity (K a) (y (firstTwo a b))*lawDensity (K b) (y (secondTwo a b)) := by
    rw [←(twoIndices a b hab).prod_comp (fun j=>lawDensity (K j.1) (y j)),Fintype.prod_bool]
    rfl
  rw [prod]
  congr 1
  apply congrArg F
  funext v
  exact ((twoLabels X a b hab).symm_apply_apply (fun j=>y j v)).symm

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
