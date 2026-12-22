module

public import Supplement.PhysicalSelectedMiddleMatchingPairEnvelope

/-! The matching-pair cap stated in the native reserved-cut forms `diagonalLaw`
and `indepLaw`, on the joint label of the same two physical blocks. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair.MatchingPair
open Finset Sarkozy.PartV Sarkozy.BlockSpecPaper Sarkozy.FirstStagePaper Sarkozy.CancellationSteps
  Sarkozy.MainAnchor Sarkozy.ClassData Sarkozy.RecordExpansion

set_option maxRecDepth 6000
set_option exponentiation.threshold 1024

abbrev JointHalf (b c : Blk) := reservedCut.Half→(Label b×Label c)

def combine {b c : Blk} (x : Half b) (y : Half c) : JointHalf b c := fun a=>(x a,y a)

def separate (b c : Blk) : JointHalf b c ≃ Half b × Half c where
  toFun z := (fun a=>(z a).1,fun a=>(z a).2)
  invFun z := combine z.1 z.2
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def jointHalfWeight (w : Target.Weil) (b c : Blk) (s t : Bool) (z : JointHalf b c) : ℝ :=
  halfWeight w b (orientation s) (fun a=>(z a).1)*halfWeight w c (orientation t) (fun a=>(z a).2)

theorem joint_expectation (w : Target.Weil) {b c : Blk} (s t : Bool) (F : JointHalf b c→ℝ) :
    (∑z,jointHalfWeight w b c s t z*F z)=pairE w s t (fun x y=>F (combine x y)) := by
  let G (xy : Half b×Half c) := (halfWeight w b (orientation s) xy.1*halfWeight w c (orientation t) xy.2)*F (combine xy.1 xy.2)
  calc _ = ∑z : Half b×Half c,G z := Fintype.sum_equiv (separate b c) _ _ (fun _=>rfl)
       _ = _ := by simp only [G,Fintype.sum_prod_type,pairE,halfE,mul_sum,mul_assoc]

private theorem mass_one (w : Target.Weil) (b c : Blk) (s t : Bool) : ∑z,jointHalfWeight w b c s t z=1 := by
  have h := joint_expectation w s t (fun _ : JointHalf b c=>1)
  simp only [mul_one] at h
  rw [h,labels_read w s t 0 0 (fun (_ : Label b) (_ : Label c)=>1)]
  simp only [labelsE,base_uniform,sum_const,card_univ,nsmul_eq_mul,mul_one]
  have nb : size b≠0 := by unfold size;exact_mod_cast Fintype.card_ne_zero
  have nc : size c≠0 := by unfold size;exact_mod_cast Fintype.card_ne_zero
  change (size b)⁻¹*(size b*((size c)⁻¹*size c))=1
  rw [inv_mul_cancel₀ nc,mul_one,inv_mul_cancel₀ nb]

theorem physical_pair_forms (w : Target.Weil) {b c : Blk} (s t : Bool) (F : JointHalf b c→ℝ) :
    let m := jointHalfWeight w b c s t
    envelope w s t (fun x y=>F (combine x y))+(capQ (classIndex s t):ℝ)*reservedCut.form (indepLaw reservedCut m) F F ≤
      (capQ (classIndex s t):ℝ)*reservedCut.form (reservedCut.diagonalLaw m) F F := by
  dsimp only
  rw [form_indepLaw,mass_one,div_one,reservedCut.form_diagonalLaw]
  have hd : (∑z,jointHalfWeight w b c s t z*(F z*F z))=pairE w s t (fun x y=>F (combine x y)^2) := by
    simp_rw [pow_two]
    exact joint_expectation w (b:=b) (c:=c) s t (fun z=>F z*F z)
  have hi := joint_expectation (b:=b) (c:=c) w s t F
  have h := physical_envelope_mean_reserve (b:=b) (c:=c) w s t (fun x y=>F (combine x y))
  rw [independent_eq,pow_two] at h
  simpa only [mul_assoc,hd,hi] using h

end Sarkozy.RecordInduction.Selected.Repair.MatchingPair
