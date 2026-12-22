module

public import Supplement.PhysicalSelectedMiddleMatchingTwoLabels

/-! The full product energy on a distinguished pair of physical coordinates
is the exact matching pair product energy with their two slots regrouped. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Sarkozy.TheoremC Sarkozy.EnvelopeSteps

set_option maxRecDepth 8192
set_option synthInstance.maxSize 512

def boolJoin {A B : Type} (x : A) (y : B) : ∀k,pairFam A B k
  | true=>x
  | false=>y

private theorem energy_iterated {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (K : SlotMeasure A) (O : SlotMeasure B) (F : (∀k,pairFam A B k)→ℝ) :
    jointEnergy K O F=K (fun x=>O (fun y=>∏v,F (boolJoin (x v) (y v)))) := by
  let G (z : Slot→A×B) := ∏v,F (boolJoin (z v).1 (z v).2)
  have h (z : Slot→∀k,pairFam A B k) : G (fun v=>(z v true,z v false))=∏v,F (z v) := by
    apply prod_congr rfl
    intro v _
    apply congrArg F
    funext k
    cases k <;> rfl
  calc jointEnergy K O F=binary K O G := by
         change (tensorLaw (pairLaws K O)) (fun z=>∏v,F (z v))=(tensorLaw (pairLaws K O)) (fun z=>G (fun v=>(z v true,z v false)))
         exact congrArg (tensorLaw (pairLaws K O)) (funext fun z=>(h z).symm)
       _ = _ := binary_apply K O G

variable {J : Type} [Fintype J] [DecidableEq J] {X : J→Type} [∀j,Fintype (X j)] [∀j,DecidableEq (X j)]

def mergeTwo (a b : J) (z : ∀k,pairFam (X a×X b) (OutLabel (X:=X) {a,b}) k) : ∀j,X j :=
  merge (X:=X) {a,b} (boolJoin (fillTwo X a b (z true)) (z false))

theorem full_pair_energy (a b : J) (hab : a≠b) (K : ∀j,SlotMeasure (X j)) (F : (∀j,X j)→ℝ) :
    diagonalIntegral (tensorLaw K) F =
      jointEnergy (binary (K a) (K b)) (tensorLaw fun j : {j // j∉({a,b}:Finset J)}=>K j.1) (fun z=>F (mergeTwo a b z)) := by
  rw [←jointEnergy_tensor ({a,b} : Finset J) K F,energy_iterated,energy_iterated]
  exact inside_two a b hab K _

theorem updated_pair_energy (a b : J) (hab : a≠b) (K : ∀j,SlotMeasure (X j)) (Z : SlotMeasure (X a)) (W : SlotMeasure (X b))
    (F : (∀j,X j)→ℝ) :
    diagonalIntegral (tensorLaw (Function.update (Function.update K a Z) b W)) F=
      jointEnergy (binary Z W) (tensorLaw fun j : {j // j∉({a,b}:Finset J)}=>K j.1) (fun z=>F (mergeTwo a b z)) := by
  let Q:=Function.update (Function.update K a Z) b W
  have hQ (j : {j // j∉({a,b}:Finset J)}) : Q j.1=K j.1 := by
    have ha : j.1≠a := fun he=>j.2 (mem_insert.mpr (Or.inl he))
    have hb : j.1≠b := fun he=>j.2 (mem_insert.mpr (Or.inr (mem_singleton.mpr he)))
    simp only [Q,Function.update_of_ne hb,Function.update_of_ne ha]
  have h:=full_pair_energy a b hab Q F
  change _=jointEnergy (binary (Q a) (Q b)) (tensorLaw (fun j : {j // j∉({a,b}:Finset J)}=>Q j.1)) _ at h
  rw [funext hQ] at h
  simpa only [Q,Function.update_of_ne hab,Function.update_self] using h

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
