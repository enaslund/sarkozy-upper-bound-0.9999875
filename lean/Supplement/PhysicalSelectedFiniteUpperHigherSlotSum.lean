module

public import Supplement.PhysicalSelectedFiniteUpperHigherSubsets

/-! Sum the two independent background colours, preserve the skew parity
of the upper block, and separate the parity of the two middle arm sets. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
open Finset Function Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice
open Classical
variable {J : Type} [Fintype J]

private theorem sum_switch {I : Type} (s : Finset I) (q : I → Prop) [DecidablePred q]
    (p : I → ℝ) (a b : ℝ) :
    (∑i∈s,p i*(if q i then a else b)) =
    (∑i∈s.filter q,p i)*a+(∑i∈s.filter (fun i => ¬q i),p i)*b := by
  simp only [sum_mul,sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : q i <;> simp [h]

omit [Fintype J] in
private theorem split_high (m : Finset J) (p : J → ℝ) (a b : ℝ) :
    (∑T∈m.powerset.filter (fun T => 2≤T.card),(∏i∈T,p i)*(if Even T.card then a else b)) =
      higherSubsetPrice m false p*a+higherSubsetPrice m true p*b := by
  rw [sum_switch]
  simp only [higherSubsetPrice,paritySets,Bool.false_eq_true,ite_true,ite_false,filter_filter,Nat.not_even_iff_odd]
  simp only [and_comm]

noncomputable def markedParityCost (m : Finset J) (p : J → ℝ) (ce co : ℝ) :=
  armSubsetPrice m false p*(higherSubsetPrice m false p*ce+higherSubsetPrice m true p*co) +
  armSubsetPrice m true p*(higherSubsetPrice m false p*co+higherSubsetPrice m true p*ce)

omit [Fintype J] in
private theorem middle_sets (m : Finset J) (p : J → ℝ) (ce co : ℝ) :
    (∑F∈m.powerset,∑T∈m.powerset.filter (fun T => 2≤T.card),
      (∏a∈F,p a)*(∏a∈T,p a)*(if Even (F.card+T.card) then ce else co)) =
      markedParityCost m p ce co := by
  let w (F : Finset J) := ∏a∈F,p a
  have inner (F : Finset J) : (∑T∈m.powerset.filter (fun T => 2≤T.card),
      w F*w T*(if Even (F.card+T.card) then ce else co)) = w F*
        (if Even F.card then higherSubsetPrice m false p*ce+higherSubsetPrice m true p*co
         else higherSubsetPrice m false p*co+higherSubsetPrice m true p*ce) := by
    simp only [mul_assoc,←mul_sum]
    apply congrArg (w F*·)
    by_cases h : Even F.card
    · simp only [Nat.even_add,h,true_iff,ite_true]
      exact split_high m p ce co
    · simp only [Nat.even_add,h,false_iff,ite_false,ite_not]
      exact split_high m p co ce
  change (∑F∈m.powerset,∑T∈m.powerset.filter (fun T => 2≤T.card),w F*w T*_) = _
  simp_rw [inner]
  rw [sum_switch]
  simp only [markedParityCost,armSubsetPrice,paritySets,ite_true,Bool.false_eq_true,ite_false,Nat.not_even_iff_odd,w]

/-- Bound the upper fibre at the required parity before completing the
middle site weights. -/
theorem higher_slots_sum (u m : Finset J) (x v g : J → ℝ) (P : (J → Option ChangeType) → ℝ)
    (hx : ∀a,0≤x a) (hv : ∀a,0≤v a) (hg : ∀a,0≤g a) (ce co : ℝ)
    (upper : ∀ n : ℕ,(∑κ∈orientationsOn u (fun k => Even (k+n)),P κ) ≤ if Even n then ce else co) :
    (∑t∈higherSlots u m,slotCost x v g P t) ≤
      ((∏a∈m,(1+v a))*(∏a∈m,(1+g a)))*markedParityCost m x ce co := by
  let W (p : J → ℝ) (f : Finset J) := ∏a∈f,p a
  let O := orientationsOn u (fun _ => True)
  have filter_eq (n) : O.filter (fun κ => Even ((skewSites κ).card+n)) = orientationsOn u (fun k => Even (k+n)) := by
    ext κ
    simp only [O,mem_filter,mem_orientationsOn,and_true,and_assoc]
  have bound (F T V G : Finset J) :
      (∑κ∈O,if Even ((skewSites κ).card+F.card+T.card) then W x F*W x T*W v V*W g G*P κ else 0) ≤
      W v V*W g G*(W x F*W x T*(if Even (F.card+T.card) then ce else co)) := by
    have n : 0 ≤ W x F*W x T*W v V*W g G :=
      mul_nonneg (mul_nonneg (mul_nonneg (prod_nonneg fun a _ => hx a) (prod_nonneg fun a _ => hx a))
        (prod_nonneg fun a _ => hv a)) (prod_nonneg fun a _ => hg a)
    rw [←sum_filter,show O.filter (fun κ => Even ((skewSites κ).card+F.card+T.card)) =
      orientationsOn u (fun k => Even (k+(F.card+T.card))) by simpa only [Nat.add_assoc] using filter_eq (F.card+T.card),←mul_sum]
    exact (mul_le_mul_of_nonneg_left (upper _) n).trans_eq (by ring)
  let c (F T : Finset J) := W x F*W x T*(if Even (F.card+T.card) then ce else co)
  have bg (F T : Finset J) : (∑V∈m.powerset,∑G∈m.powerset,W v V*W g G*c F T)=
      ((∏a∈m,(1+v a))*(∏a∈m,(1+g a)))*c F T := by
    simp only [←sum_mul,←mul_sum,Finset.prod_one_add,W]
  rw [higherSlots,sum_filter]
  simp only [slotCost,sum_product]
  apply (sum_le_sum fun F _ => sum_le_sum fun T _ => sum_le_sum fun V _ => sum_le_sum fun G _ => bound F T V G).trans
  change (∑F∈m.powerset,∑T∈m.powerset.filter (fun T => 2≤T.card),
    ∑V∈m.powerset,∑G∈m.powerset,W v V*W g G*c F T) ≤ _
  simp_rw [bg,←mul_sum]
  rw [show (∑F∈m.powerset,∑T∈m.powerset.filter (fun T => 2≤T.card),c F T)=markedParityCost m x ce co from middle_sets m x ce co]

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
