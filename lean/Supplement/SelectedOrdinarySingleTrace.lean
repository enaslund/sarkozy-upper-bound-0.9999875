module

public import Supplement.SelectedOrdinarySingleStrands
public import Supplement.SelectedOrdinaryMarginalExpansion

/-! The summands with no moving leaf depend only on the fixed middle. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Single
open Finset Sarkozy.Labellings Sarkozy.Target Sarkozy.SecondOrder Marginal
variable {p : ℕ} [Fact p.Prime]

theorem purely_fixed (b x : Flat p) (T : Key) (h : ¬T.toRight.Nonempty) :
    starW (labels b x) T=starW (labels b (fun _=>0)) T := by
  unfold starW
  apply congrArg ((1/(p:ℝ))*·)
  apply sum_congr rfl;intro z _
  apply prod_congr rfl
  rintro (i|i) m
  · rfl
  · exact (h ⟨i,mem_toRight.mpr m⟩).elim

noncomputable def fixedTerm (d : Bool) (b : Flat p) (T : Key) : ℝ :=
  if T.toRight.Nonempty then 0 else (coeff d T:ℝ)*starW (labels b (fun _=>0)) T

noncomputable def fixedPart (d : Bool) (b : Flat p) := ∑T∈allTerms,fixedTerm d b T

theorem soft_sum (h3 : p%4=3) (d : Bool) (b x : Flat p) :
    (∑j,soft b x d j)=∑T∈allTerms,(coeff d T:ℝ)*starW (labels b x) T := by
  simp_rw [soft_eq h3]
  rw [sum_comm]
  exact sum_congr rfl fun T _=>by simp only [coeff,Int.cast_sum,sum_mul]

theorem grouped (d : Bool) (b x : Flat p) : (∑i,strand d b x i)=
    ∑T∈active,(coeff d T:ℝ)*tau p (roots b x (pivot T) T) (x (pivot T)) := by
  simp only [strand,Marginal.group,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl;intro T _
  simp only [sum_ite_eq,mem_univ,ite_true]

set_option maxHeartbeats 1200000 in
theorem remainder (h3 : p%4=3) (d : Bool) {b x : Flat p} (hb : Function.Injective b) (good : x∈S b) :
    |(∑j,soft b x d j)-fixedPart d b-∑i,strand d b x i|≤12288/(p:ℝ) := by
  classical
  let f := fun T : Key=>(coeff d T:ℝ)*starW (labels b x) T
  let q := fun T : Key=>(coeff d T:ℝ)*tau p (roots b x (pivot T) T) (x (pivot T))
  have odd : p≠2 := by omega
  have pp : (0:ℝ)<p := Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have pt (T : Key) (m : T∈allTerms) :
      |(f T-fixedTerm d b T)-(if T∈active then q T else 0)|≤|(coeff d T:ℝ)|/(p:ℝ) := by
    by_cases a : T∈active
    · have mov : T.toRight.Nonempty := (mem_filter.mp a).2.1
      simp only [a,ite_true,fixedTerm,mov,sub_zero]
      have e := starW_eq_tau (labels_inj hb good) (pivot_mem (show T∈Marginal.group (pivot T) from mem_filter.mpr ⟨a,rfl⟩))
      change starW (labels b x) T=tau p (roots b x (pivot T) T) (x (pivot T))-_ at e
      unfold f q
      by_cases even : Even T.card
      · rw [ite_eq_left even] at e
        rw [e,show (coeff d T:ℝ)*(tau p (roots b x (pivot T) T) (x (pivot T))-1/p)-
          (coeff d T:ℝ)*tau p (roots b x (pivot T) T) (x (pivot T))= -(coeff d T:ℝ)/p by ring,
          abs_div,abs_neg,abs_of_pos pp]
      · rw [ite_eq_right even,sub_zero] at e
        rw [e,sub_self,abs_zero];positivity
    · rw [ite_eq_right a,sub_zero]
      by_cases var : T.toRight.Nonempty
      · rw [fixedTerm,ite_eq_left var,sub_zero]
        have hcard : T.card<3 := by by_contra! n;exact a (mem_filter.mpr ⟨m,var,n⟩)
        have ne : T.Nonempty := by obtain ⟨j,k⟩:=var;exact ⟨.inr j,mem_toRight.mp k⟩
        have split : T.card=1 ∨ T.card=2 := by have:=card_pos.mpr ne;omega
        rw [show f T=_ from rfl,abs_mul]
        rcases split with one|two
        · obtain ⟨j,e⟩:=card_eq_one.mp one
          rw [e,starW_singleton odd,abs_zero,mul_zero];positivity
        · obtain ⟨j,k,jk,e⟩:=card_eq_two.mp two
          rw [e,starW_pair odd (labels_inj hb good) jk]
          simp [abs_of_pos pp,div_eq_mul_inv]
      · dsimp only [f]
        rw [fixedTerm,ite_eq_right var,purely_fixed b x T var,sub_self,abs_zero]
        positivity
  rw [soft_sum h3,grouped]
  have sub : active⊆allTerms := filter_subset ..
  have filt : allTerms.filter (fun T=>T∈active)=active := by ext T;simp only [mem_filter,and_iff_right_iff_imp];exact fun n=>sub n
  change |(∑T∈allTerms,f T)-(∑T∈allTerms,fixedTerm d b T)-∑T∈active,q T|≤_
  rw [←filt,Finset.sum_filter,←sum_sub_distrib,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum pt).trans
  rw [←sum_div]
  apply div_le_div_of_nonneg_right _ pp.le
  exact_mod_cast total_set d allTerms

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Single
