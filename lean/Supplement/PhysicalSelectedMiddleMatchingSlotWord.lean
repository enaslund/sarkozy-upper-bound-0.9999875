module

public import Supplement.PhysicalSelectedMiddleMatchingChamberLaw
public import Sarkozy.EnvelopeSteps.Averaging

/-! The actual joined four-half signed measure. Each chart word is precisely
the push-forward of the original two-star word by the same slot permutation. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Sarkozy.PartV Sarkozy.BlockSpecPaper Sarkozy.CancellationSteps Sarkozy.MainAnchor Sarkozy.FirstStagePaper
  Sarkozy.TheoremC Sarkozy.Envelopes MatchingPair
open scoped BigOperators

set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def slotEquiv (k : Fin 6) : Slot ≃ Slot where
  toFun z := (chartSlot k z.1,z.2)
  invFun z := (chartSlot (reverseChamber k) z.1,z.2)
  left_inv z := by
    have h : ∀ k u, chartSlot (reverseChamber k) (chartSlot k u)=u := by decide +kernel
    exact Prod.ext (h k z.1) rfl
  right_inv z := by
    have h : ∀ k u, chartSlot k (chartSlot (reverseChamber k) u)=u := by decide +kernel
    exact Prod.ext (h k z.1) rfl

private theorem slot_join {A : Type} (k : Fin 6) (x y : reservedCut.Half→A) :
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

noncomputable def quad (w : Target.Weil) {b c : Blk} (s t : Bool)
    (f : Half b→Half c→Half b→Half c→ℝ) := pairE w s t (fun x y=>pairE w s t (f x y))

private theorem pair_move (w : Target.Weil) {b c : Blk} (s t : Bool) (k : Fin 6) (f : Half b→Half c→ℝ) :
    pairE w s t (fun x y=>f (move k x) (move k y))=pairE w s t f := by
  unfold pairE
  simp_rw [half_move]
  exact half_move w b s k (fun x=>halfE w c (orientation t) (f x))

private theorem quad_move (w : Target.Weil) {b c : Blk} (s t : Bool) (k : Fin 6)
    (f : Half b→Half c→Half b→Half c→ℝ) :
    quad w (b:=b) (c:=c) s t (fun x y z q=>f (move k x) (move k y) (move k z) (move k q))=quad w (b:=b) (c:=c) s t f := by
  unfold quad
  simp_rw [pair_move]
  exact pair_move w s t k (fun x y=>pairE w s t (f x y))

theorem quad_congr (w : Target.Weil) {b c : Blk} (s t : Bool) {f g : Half b→Half c→Half b→Half c→ℝ}
    (h : ∀x y z q,f (chartPlace b s x) (chartPlace c t y) (chartPlace b s z) (chartPlace c t q)=
      g (chartPlace b s x) (chartPlace c t y) (chartPlace b s z) (chartPlace c t q)) :
    quad w (b:=b) (c:=c) s t f=quad w (b:=b) (c:=c) s t g := by
  unfold quad pairE
  simp only [chart_expectation,h]

private theorem quad_scale (w : Target.Weil) {b c : Blk} (s t : Bool) (a : ℝ) (f : Half b→Half c→Half b→Half c→ℝ) :
    quad w (b:=b) (c:=c) s t (fun x y z q=>a*f x y z q)=a*quad w (b:=b) (c:=c) s t f := by
  simp only [quad,pair_mul]

noncomputable def wordLaw (w : Target.Weil) (b c : Blk) (s t : Bool) (k : Fin 6) : SlotMeasure (Label b×Label c) where
  toFun F := quad w (b:=b) (c:=c) s t (fun x y z q=>F (reservedCut.join (combine (b:=b) (c:=c) x y) (combine (b:=b) (c:=c) z q))*
    (chamberKernel b s k x z*chamberKernel c t k y q))
  map_add' F G := by simp only [quad,pairE,halfE,Pi.add_apply,add_mul,mul_add,sum_add_distrib]
  map_smul' a F := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,quad_scale]

theorem word_apply (w : Target.Weil) (b c : Blk) (s t : Bool) (k : Fin 6) (F : (Slot→Label b×Label c)→ℝ) :
    wordLaw w b c s t k F=quad w (b:=b) (c:=c) s t (fun x y z q=>F (reservedCut.join (combine (b:=b) (c:=c) x y) (combine (b:=b) (c:=c) z q))*
      (chamberKernel b s k x z*chamberKernel c t k y q)) := by
  simp only [wordLaw,LinearMap.coe_mk,AddHom.coe_mk]

/-- The orbit is an equality of signed laws on all 72 slots. -/
theorem word_slotPush (w : Target.Weil) (b c : Blk) (s t : Bool) (k : Fin 6) :
    wordLaw w b c s t k=slotPush (slotEquiv k) (wordLaw w b c s t 0) := by
  apply LinearMap.ext
  intro F
  rw [slotPush_apply,word_apply,word_apply]
  let f (x : Half b) (y : Half c) (z : Half b) (q : Half c) := F (reservedCut.join (combine (b:=b) (c:=c) x y) (combine (b:=b) (c:=c) z q))*
      (chamberKernel b s k x z*chamberKernel c t k y q)
  change quad w (b:=b) (c:=c) s t f=_
  rw [←quad_move w s t k f]
  apply quad_congr
  intro x y z q
  simp only [f,kernel_move,chamber_identity,slot_join]
  rfl

theorem word_form (w : Target.Weil) (b c : Blk) (s t : Bool) (k : Fin 6) (F G : JointHalf b c→ℝ) :
    reservedCut.form (wordLaw w b c s t k) F G=quad w (b:=b) (c:=c) s t (fun x y z q=>F (combine (b:=b) (c:=c) x y)*G (combine (b:=b) (c:=c) z q)*
      (chamberKernel b s k x z*chamberKernel c t k y q)) := by
  unfold ReflectionCut.form
  simp only [word_apply,reservedCut.join_plus,reservedCut.join_minus]

theorem word_quadratic (w : Target.Weil) (b c : Blk) (s t : Bool) (k : Fin 6) (F : JointHalf b c→ℝ) :
    reservedCut.form (wordLaw w b c s t k) F F=rawChamber w s t k (fun x y=>F (combine (b:=b) (c:=c) x y)) := by
  rw [word_form]
  simp only [quad,rawChamber,mul_assoc,pair_mul]

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
