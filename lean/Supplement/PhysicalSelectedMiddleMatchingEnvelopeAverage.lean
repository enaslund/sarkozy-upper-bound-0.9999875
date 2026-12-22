module

public import Supplement.PhysicalSelectedMiddleMatchingCoordinateTransport
public import Supplement.PhysicalSelectedMiddleMatchingEnvelopeLaw

/-! The same unaveraged positive witness has the checked average energies
on any actual one-reflection or six-chamber invariant exterior. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Sarkozy.PartV Sarkozy.BlockSpecPaper Sarkozy.CancellationSteps Sarkozy.MainAnchor Sarkozy.FirstStagePaper
  Sarkozy.TheoremC Sarkozy.Envelopes Sarkozy.RecordExpansion Sarkozy.ClassData Sarkozy.EnvelopeSteps MatchingPair

set_option synthInstance.maxSize 1024
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

private def projectionPerm (s : Bool) (k : Fin 6) : Fin 3 ≃ Fin 3 where
  toFun := act s k
  invFun := act s (reverseChamber k)
  left_inv i := (by decide +kernel : ∀q l a,act q (reverseChamber l) (act q l a)=a) s k i
  right_inv i := (by decide +kernel : ∀q l a,act q l (act q (reverseChamber l) a)=a) s k i

private theorem matrix_reindex (s t : Bool) (k : Fin 6) (v : Fin 3→Fin 3→ℝ)
    (hi : ∀i j,v i j=v (act s k i) (act t k j)) :
    (∑i,∑j,(weight s t i j:ℝ)*v i j)=∑i,∑j,(weight s t (act s k i) (act t k j):ℝ)*v i j := by
  rw [←(projectionPerm s k).sum_comp (fun i=>∑j,(weight s t i j:ℝ)*v i j)]
  apply sum_congr rfl
  intro i _
  change (∑j,(weight s t (act s k i) j:ℝ)*v (act s k i) j)=_
  rw [←(projectionPerm t k).sum_comp (fun j=>(weight s t (act s k i) j:ℝ)*v (act s k i) j)]
  exact sum_congr rfl fun j _=>congrArg (fun z=>(weight s t (act s k i) (act t k j):ℝ)*z) (hi i j).symm

private theorem matrix_full (s t : Bool) (v : Fin 3→Fin 3→ℝ) (hi : ∀k i j,v i j=v (act s k i) (act t k j)) :
    (∑i,∑j,(weight s t i j:ℝ)*v i j)=∑i,∑j,(chamberWeight s t i j:ℝ)*v i j := by
  let E:=∑i,∑j,(weight s t i j:ℝ)*v i j
  have hc i j : (chamberWeight s t i j:ℝ)=(∑k,(weight s t (act s k i) (act t k j):ℝ))/6 := by
    unfold chamberWeight
    push_cast
    rfl
  calc E=(∑_k : Fin 6,E)/6 := by simp
       _=(∑k,∑i,∑j,(weight s t (act s k i) (act t k j):ℝ)*v i j)/6 :=
         congrArg (·/6) (sum_congr rfl fun k _=>matrix_reindex s t k v (hi k))
       _=_ := by
         rw [sum_comm (f:=fun k i=>∑j,(weight s t (act s k i) (act t k j):ℝ)*v i j)]
         simp only [hc,div_mul_eq_mul_div,sum_mul,sum_div]
         exact sum_congr rfl fun _ _=>sum_comm

private theorem matrix_reflected (s t : Bool) (v : Fin 3→Fin 3→ℝ) (hi : ∀i j,v i j=v (act s 1 i) (act t 1 j)) :
    (∑i,∑j,(weight s t i j:ℝ)*v i j)=∑i,∑j,(reflWeight s t i j:ℝ)*v i j := by
  have h:=matrix_reindex s t 1 v hi
  have h0 : ∀s i,act s 0 i=i := by decide +kernel
  have hc i j : (reflWeight s t i j:ℝ)=((weight s t i j:ℝ)+(weight s t (act s 1 i) (act t 1 j):ℝ))/2 := by
    unfold reflWeight
    push_cast
    rw [h0,h0]
  simp only [hc,div_mul_eq_mul_div,add_mul,←sum_div,sum_add_distrib]
  linarith only [h]

variable {X : Type} [Fintype X] [DecidableEq X]

private theorem weighted_energy {A : Type} [Fintype A] [DecidableEq A] (P : Fin 3→Fin 3→SlotMeasure A) (c : Fin 3→Fin 3→ℝ)
    (O : SlotMeasure X) (F : (∀k,pairFam A X k)→ℝ) :
    jointEnergy (∑i,∑j,c i j • P i j) O F=∑i,∑j,c i j*jointEnergy (P i j) O F := by
  simp only [←jointEnergyL_apply,map_sum,map_smul,smul_eq_mul]

theorem placed_energy (w : Target.Weil) (b c : Blk) (s t : Bool) (W : Fin 3→Fin 3→ℚ)
    (O : SlotMeasure X) (F : (∀k,pairFam (Label b×Label c) X k)→ℝ) :
    jointEnergy (placedEnvelope w b c s t W) O F=∑i,∑j,(W i j:ℝ)*jointEnergy (coordLaw w b c s t i j) O F := by
  unfold placedEnvelope
  exact weighted_energy (A:=Label b×Label c) (coordLaw w b c s t) (fun i j=>(W i j:ℝ)) O F

private theorem native_projectors_move (w : Target.Weil) (b c : Blk) (s t : Bool) (k : Fin 6)
    (O : SlotMeasure X) (hO : slotPush (slotEquiv k) O=O) (F : (∀l,pairFam (Label b×Label c) X l)→ℝ) (i j : Fin 3) :
    jointEnergy (coordLaw w b c s t i j) O F=jointEnergy (coordLaw w b c s t (act s k i) (act t k j)) O F := by
  calc _ = jointEnergy (slotPush (slotEquiv k) (coordLaw w b c s t (act s k i) (act t k j))) O F :=
         congrArg (fun P=>jointEnergy P O F) (coord_slotPush w b c s t k i j)
       _ = _ := jointEnergy_slotPush (slotEquiv k) _ O hO F

theorem placed_full_average (w : Target.Weil) (b c : Blk) (s t : Bool) (O : SlotMeasure X) (hO : ∀k,slotPush (slotEquiv k) O=O)
    (F : (∀k,pairFam (Label b×Label c) X k)→ℝ) :
    jointEnergy (placedEnvelope w b c s t (weight s t)) O F=jointEnergy (placedEnvelope w b c s t (chamberWeight s t)) O F := by
  rw [placed_energy,placed_energy]
  exact matrix_full s t _ fun k=>native_projectors_move w b c s t k O (hO k) F

theorem placed_half_average (w : Target.Weil) (b c : Blk) (s t : Bool) (O : SlotMeasure X) (hO : slotPush (slotEquiv 1) O=O)
    (F : (∀k,pairFam (Label b×Label c) X k)→ℝ) :
    jointEnergy (placedEnvelope w b c s t (weight s t)) O F=jointEnergy (placedEnvelope w b c s t (reflWeight s t)) O F := by
  rw [placed_energy,placed_energy]
  exact matrix_reflected s t _ (native_projectors_move w b c s t 1 O hO F)

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
