module

public import Supplement.PhysicalSelectedMiddleMatchingReflectionLaw

/-! Place each native two-coordinate centered projection on the marked
pair. Its reserved cut quadratic form is the exact adjoint energy used
in the matching-pair mask calculation. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Sarkozy.PartV Sarkozy.BlockSpecPaper Sarkozy.CancellationSteps Sarkozy.MainAnchor Sarkozy.FirstStagePaper
  Sarkozy.TheoremC Sarkozy.Envelopes Sarkozy.RecordExpansion Sarkozy.ClassData Sarkozy.EnvelopeSteps MatchingPair

set_option synthInstance.maxSize 1024
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

private theorem quad_factor (w : Target.Weil) {b c : Blk} (s t : Bool) (a : ℝ) (f : Half b→Half c→Half b→Half c→ℝ) :
    quad w (b:=b) (c:=c) s t (fun x y z q=>a*f x y z q)=a*quad w s t f := by
  simp only [quad,pair_mul]

noncomputable def coordLaw (w : Target.Weil) (b c : Blk) (s t : Bool) (i j : Fin 3) : SlotMeasure (Label b×Label c) where
  toFun F := quad w (b:=b) (c:=c) s t (fun x y z q=>F (reservedCut.join (combine (b:=b) (c:=c) x y) (combine (b:=b) (c:=c) z q))*
    (contrast b (chartRead b s i z) (chartRead b s i x)*contrast c (chartRead c t j q) (chartRead c t j y)))
  map_add' F G := by simp only [quad,pairE,halfE,Pi.add_apply,add_mul,mul_add,sum_add_distrib]
  map_smul' a F := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,quad_factor]

theorem coord_apply (w : Target.Weil) (b c : Blk) (s t : Bool) (i j : Fin 3) (F : (Slot→Label b×Label c)→ℝ) :
    coordLaw w b c s t i j F=quad w (b:=b) (c:=c) s t (fun x y z q=>F (reservedCut.join (combine (b:=b) (c:=c) x y) (combine (b:=b) (c:=c) z q))*
      (contrast b (chartRead b s i z) (chartRead b s i x)*contrast c (chartRead c t j q) (chartRead c t j y))) := by
  simp only [coordLaw,LinearMap.coe_mk,AddHom.coe_mk]

theorem coord_form (w : Target.Weil) (b c : Blk) (s t : Bool) (i j : Fin 3) (F G : JointHalf b c→ℝ) :
    reservedCut.form (coordLaw w b c s t i j) F G=labelsE b c (fun u v=>
      adjoint w s t i j (fun x y=>F (combine x y)) u v*adjoint w s t i j (fun x y=>G (combine x y)) u v) := by
  let F₀ (x : Half b) (y : Half c) := F (combine x y)
  let G₀ (x : Half b) (y : Half c) := G (combine x y)
  have h:=(adjoint_replay w s t i j F₀ (adjoint w s t i j G₀) (adjoint_centered w s t i j G₀).1 (adjoint_centered w s t i j G₀).2).symm
  rw [←h]
  unfold ReflectionCut.form
  simp only [coord_apply,reservedCut.join_plus,reservedCut.join_minus,quad,adjoint,mul_assoc,pair_mul,F₀,G₀]

theorem coord_symmetry (w : Target.Weil) (b c : Blk) (s t : Bool) (i j : Fin 3) (F G : JointHalf b c→ℝ) :
    reservedCut.form (coordLaw w b c s t i j) F G=reservedCut.form (coordLaw w b c s t i j) G F := by
  rw [coord_form,coord_form]
  exact congrArg (labelsE b c) (funext fun u=>funext fun v=>mul_comm _ _)

theorem coord_quad (w : Target.Weil) (b c : Blk) (s t : Bool) (i j : Fin 3) (F : JointHalf b c→ℝ) :
    reservedCut.form (coordLaw w b c s t i j) F F=coordinateEnergy w s t (fun x y=>F (combine x y)) i j := by
  simpa only [coordinateEnergy,pow_two] using coord_form w b c s t i j F F

theorem coord_positive (w : Target.Weil) (b c : Blk) (s t : Bool) (i j : Fin 3) :
    reservedCut.Positive (coordLaw w b c s t i j) := by
  refine ⟨coord_symmetry w b c s t i j,fun F=>?_⟩
  rw [coord_quad]
  exact coordinate_nonneg w s t _ i j

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
