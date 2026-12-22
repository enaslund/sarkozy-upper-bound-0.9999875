module

public import Supplement.SelectedUpperRowReservedFoldPhysical
public import Supplement.SelectedUpperRowPathData
public import Sarkozy.JointRows.RawIndicator

/-! Identify the raw two-edge and five-edge kernels with the accepting
events in the two actual pinned conditional laws. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.Path
open Finset Sarkozy.JointRows Sarkozy.Labellings
variable {p : ℕ} [Fact p.Prime]

private theorem f_edges (x y : Y p) :
    (∀ e∈Coll.pairSet Fsign,quadraticChar (ZMod p) ((Fsign e.1 e.2:ZMod p)*(y e.2-x e.1))=1) ↔
    quadraticChar (ZMod p) (y 1-x 0)=1 ∧ quadraticChar (ZMod p) (y 2-x 0)=1 ∧
    quadraticChar (ZMod p) (y 0-x 1)=1 ∧ quadraticChar (ZMod p) (y 2-x 1)=1 ∧ quadraticChar (ZMod p) (y 1-x 2)=1 := by
  have e : Coll.pairSet Fsign={((0:Fin 3),(1:Fin 3)),(0,2),(1,0),(1,2),(2,1)} := by decide +kernel
  rw [e]
  simp [Fsign]

private theorem e_edges (x y : Y p) :
    (∀ e∈Coll.pairSet Esign,quadraticChar (ZMod p) ((Esign e.1 e.2:ZMod p)*(y e.2-x e.1))=1) ↔
    quadraticChar (ZMod p) (y 2-x 0)=1 ∧ quadraticChar (ZMod p) (x 2-y 0)=1 := by
  have e : Coll.pairSet Esign={((0:Fin 3),(2:Fin 3)),(2,0)} := by decide +kernel
  rw [e]
  simp [Esign]
  intro _
  apply iff_of_eq
  congr 2
  ring

def event (s : Bool) (b x y : Y p) := if s then FoldAdmissible b x y else Admissible b x y

theorem compatible_iff (s : Bool) (b x y : Y p) (hb : Function.Injective b) :
    event s b x y ↔ x∈support b ∧ y∈support b ∧ Coll.Compatible (sign s) x y := by
  cases s
  · simp only [event,sign,Bool.false_eq_true,ite_false,Admissible,FoldProduct.inj_rows,support_iff,
      FoldProduct.rowOK_iff,Coll.Compatible,e_edges]
    tauto
  · simp only [event,sign,ite_true,FoldAdmissible,FoldProduct.inj_rows,support_iff,
      FoldProduct.rowOK_iff,Coll.Compatible,f_edges]
    tauto

open Classical in
theorem raw_weight (s : Bool) (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p))
    (b : Y p) (hb : Function.Injective b) (x y : Y p) :
    (ref hp h3 W b).weight x*(ref hp h3 W b).weight y*Coll.rawKer (sign s) x y=
      if event s b x y then ((support b).card:ℝ)⁻¹^2 * (2:ℝ)^(Coll.pairSet (sign s)).card else 0 := by
  rw [ref_weight,ref_weight,Coll.rawKer_indicator _ (signs s),compatible_iff s b x y hb]
  split_ifs <;> simp_all [pow_two]

end Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.Path
