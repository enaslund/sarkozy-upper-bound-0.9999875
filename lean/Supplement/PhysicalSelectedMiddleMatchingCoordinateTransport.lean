module

public import Supplement.PhysicalSelectedMiddleMatchingCoordinateLaw

/-! The common physical permutation transports each of the nine placed
coordinate Gram projectors, with the E₁ coordinate names conjugated. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Sarkozy.PartV Sarkozy.BlockSpecPaper Sarkozy.CancellationSteps Sarkozy.MainAnchor Sarkozy.FirstStagePaper
  Sarkozy.TheoremC Sarkozy.Envelopes Sarkozy.RecordExpansion Sarkozy.ClassData Sarkozy.EnvelopeSteps MatchingPair

set_option synthInstance.maxSize 1024
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

private theorem join_move {A : Type} (k : Fin 6) (x y : reservedCut.Half→A) :
    reservedCut.join x y ∘ slotEquiv k=reservedCut.join (x ∘ halfMove k) (y ∘ halfMove k) := by
  apply reservedCut.configurationEquiv.injective
  apply Prod.ext
  · funext v
    change reservedCut.join x y (halfMove k v).1=reservedCut.join _ _ v.1
    rw [reservedCut.join_plus,reservedCut.join_plus]
    rfl
  · funext v
    change reservedCut.join x y (slotEquiv k (reservedCut.flip v.1))=reservedCut.join _ _ (reservedCut.flip v.1)
    have h : slotEquiv k (reservedCut.flip v.1)=reservedCut.flip (halfMove k v).1 := rfl
    rw [h,reservedCut.join_minus,reservedCut.join_minus]
    rfl

private theorem quad_invariant (w : Target.Weil) {b c : Blk} (s t : Bool) (k : Fin 6)
    (f : Half b→Half c→Half b→Half c→ℝ) :
    quad w (b:=b) (c:=c) s t (fun x y z q=>f (move k x) (move k y) (move k z) (move k q))=quad w (b:=b) (c:=c) s t f := by
  have ph (g : Half b→Half c→ℝ) : pairE w s t (fun x y=>g (move k x) (move k y))=pairE w s t g := by
    unfold pairE
    simp_rw [half_move]
    exact half_move w b s k (fun x=>halfE w c (orientation t) (g x))
  unfold quad
  simp_rw [ph]
  exact ph (fun x y=>pairE w s t (f x y))

theorem coord_slotPush (w : Target.Weil) (b c : Blk) (s t : Bool) (k : Fin 6) (i j : Fin 3) :
    coordLaw w b c s t i j=slotPush (slotEquiv k) (coordLaw w b c s t (act s k i) (act t k j)) := by
  apply LinearMap.ext
  intro F
  rw [slotPush_apply,coord_apply,coord_apply]
  let f (x : Half b) (y : Half c) (z : Half b) (q : Half c) := F (reservedCut.join (combine (b:=b) (c:=c) x y) (combine (b:=b) (c:=c) z q))*
    (contrast b (chartRead b s i z) (chartRead b s i x)*contrast c (chartRead c t j q) (chartRead c t j y))
  change quad w (b:=b) (c:=c) s t f=_
  rw [←quad_invariant w s t k f]
  apply quad_congr
  intro x y z q
  simp only [f,read_move,join_move]
  rfl

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
