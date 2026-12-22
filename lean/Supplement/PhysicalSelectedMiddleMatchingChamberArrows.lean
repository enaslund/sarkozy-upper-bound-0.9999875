module

public import Supplement.PhysicalSelectedMiddleMatchingTensorPaley
public import Supplement.PhysicalSelectedMiddleMatchingPhysicalKernel

/-! Replay of each signed pair of Paley arrows on its two genuine physical
half laws through the two projected label adjoints. The same chamber acts
at both marked blocks. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Sarkozy.PartV Sarkozy.BlockSpecPaper Sarkozy.CancellationSteps Sarkozy.MainAnchor Sarkozy.FirstStagePaper MatchingPair
open scoped BigOperators

set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def reverseChamber : Fin 6→Fin 6 := ![0,1,2,4,3,5]

def mark (s : Bool) (k : Fin 6) (i : Fin 2) : Fin 3 := act s (reverseChamber k) i.castSucc

noncomputable def chamberKernel (b : Blk) (s : Bool) (k : Fin 6) (x y : Half b) :=
  ∑i : Fin 2,labelKernel b (chartRead b s (mark s k i) x) (chartRead b s (mark s k (1-i)) y)

theorem chamber_identity (b : Blk) (s : Bool) (x y : Half b) : chamberKernel b s 0 x y=physicalKernel b s x y := by
  have hi : ∀ (s : Bool) (i : Fin 2), mark s 0 i=i.castSucc := by decide +kernel
  simp only [chamberKernel,hi,physicalKernel]

noncomputable def arrow (w : Target.Weil) {b c : Blk} (s t : Bool) (i j a d : Fin 3)
    (F : Half b→Half c→ℝ) :=
  pairE w s t (fun x y=>F x y*pairE w s t (fun z q=>F z q*
    (labelKernel b (chartRead b s i x) (chartRead b s a z)*labelKernel c (chartRead c t j y) (chartRead c t d q))))

private theorem arrow_eval (w : Target.Weil) {b c : Blk} (s t : Bool) (a d : Fin 3)
    (F : Half b→Half c→ℝ) (u : Label b) (v : Label c) :
    pairE w s t (fun z q=>F z q*(labelKernel b u (chartRead b s a z)*labelKernel c v (chartRead c t d q)))=
      twoOp b c (adjoint w s t a d F) u v := by
  let g (x : Label b) (y : Label c) := labelKernel b u x *labelKernel c v y
  have hl y : base b (fun x=>g x y)=0 := by
    simp only [g,mul_comm _ (labelKernel c v y),base_mul,label_rows,mul_zero]
  have hr x : base c (g x)=0 := by
    change base c (fun y=>labelKernel b u x*labelKernel c v y)=0
    simp only [base_mul,label_rows,mul_zero]
  exact (adjoint_replay w s t a d F g hl hr).symm

theorem arrow_signed (w : Target.Weil) {b c : Blk} (s t : Bool) (i j a d : Fin 3) (F : Half b→Half c→ℝ) :
    arrow w s t i j a d F=labelsE b c (fun u v=>adjoint w s t i j F u v*twoOp b c (adjoint w s t a d F) u v) := by
  have h:=twoOp_centered b c (adjoint w s t a d F)
  unfold arrow
  simp_rw [arrow_eval]
  exact (adjoint_replay w s t i j F _ h.1 h.2).symm

noncomputable def rawChamber (w : Target.Weil) {b c : Blk} (s t : Bool) (k : Fin 6) (F : Half b→Half c→ℝ) :=
  pairE w s t (fun x y=>F x y*pairE w s t (fun z q=>F z q*(chamberKernel b s k x z*chamberKernel c t k y q)))

theorem chamber_arrows (w : Target.Weil) {b c : Blk} (s t : Bool) (k : Fin 6) (F : Half b→Half c→ℝ) :
    rawChamber w s t k F=∑i : Fin 2,∑j : Fin 2,
      arrow w s t (mark s k i) (mark t k j) (mark s k (1-i)) (mark t k (1-j)) F := by
  unfold rawChamber chamberKernel arrow
  simp only [sum_mul,mul_sum,pair_sum]
  exact sum_comm

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
