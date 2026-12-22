module

public import Supplement.SelectedOrdinaryMarginalStrands

/-! Expand a softened physical column on its ten or eight signed roots and combine equal
supports before estimating the marginal. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Marginal
open Finset Sarkozy.JointRows Sarkozy.ExtractionK Sarkozy.Labellings Sarkozy.Target Sarkozy.SecondOrder
variable {p : ℕ} [Fact p.Prime]

noncomputable def columnProduct (b x : Flat p) (d : Bool) (j : I) (z : ZMod p) : ℝ :=
  ∏k∈N d j, (1+((quadraticChar (ZMod p) ((sig d j k:ZMod p)*(z-labels b x k)):ℤ):ℝ))
noncomputable def soft (b x : Flat p) (d : Bool) (j : I) : ℝ := (1/(p:ℝ))*∑z,columnProduct b x d j z
noncomputable def delta (b x : Flat p) : ℝ := ∑j,(soft b x true j-soft b x false j)

theorem sign_cases (d : Bool) (j : I) (k : V) : sig d j k=0 ∨ sig d j k=1 ∨ sig d j k= -1 := by
  cases k with
  | inl i => exact signs false i j
  | inr i => exact signs d i j

theorem neighborhood (d : Bool) (j : I) (k : V) : k∈N d j ↔ sig d j k≠0 := by
  cases k <;> simp only [N,inl_mem_disjSum,inr_mem_disjSum,pinNY,mem_filter,mem_univ,true_and,sig,Sum.elim_inl,Sum.elim_inr]

theorem soft_eq (h3 : p%4=3) (b x : Flat p) (d : Bool) (j : I) :
    soft b x d j=∑T∈allTerms,(term d j T:ℝ)*starW (labels b x) T := by
  have char (k : V) : ((quadraticChar (ZMod p) ((sig d j k:ℤ):ZMod p):ℤ):ℝ)=(sig d j k:ℝ) := by
    rcases sign_cases d j k with h|h|h <;> rw [h] <;> norm_num [Sarkozy.JointRows.PaleyGauss.chi_neg_one h3]
  have eq : soft b x d j = ∑T∈(N d j).powerset,(term d j T:ℝ)*starW (labels b x) T := by
    unfold soft columnProduct
    simp_rw [prod_one_add]
    rw [sum_comm,mul_sum]
    apply sum_congr rfl;intro T _
    have h:=starW_signs (labels b x) T (fun k=>(sig d j k:ZMod p))
    simpa only [char,term,Int.cast_prod] using h
  apply eq.trans
  apply sum_subset (subset_all d j)
  intro T _ no
  rw [term_zero (fun sub=>no (mem_powerset.mpr sub)),Int.cast_zero,zero_mul]

theorem delta_eq (h3 : p%4=3) (b x : Flat p) :
    delta b x=∑T∈allTerms,(weight T:ℝ)*starW (labels b x) T := by
  unfold delta
  simp_rw [soft_eq h3,←sum_sub_distrib]
  rw [sum_comm]
  exact sum_congr rfl fun T _=>by simp only [weight,Int.cast_sum,Int.cast_sub,sum_mul,sub_mul]

theorem pure_zero (T : Key) (h : ¬T.toRight.Nonempty) : weight T=0 := by
  unfold weight
  apply sum_eq_zero;intro j _
  apply sub_eq_zero.mpr
  apply prod_congr rfl
  rintro (i|i) m
  · rfl
  · exact (h ⟨i,mem_toRight.mpr m⟩).elim

theorem grouped (b x : Flat p) : (∑i,strand b x i)=
    ∑T∈active,(weight T:ℝ)*tau p (roots b x (pivot T) T) (x (pivot T)) := by
  simp only [strand,group,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl;intro T _
  simp only [sum_ite_eq,mem_univ,ite_true]

theorem trace_remainder (h3 : p%4=3) {b x : Flat p} (hb : Function.Injective b) (good : x∈S b) :
    |delta b x-∑i,strand b x i|≤410000000/(p:ℝ) := by
  classical
  let f := fun T : Key=>(weight T:ℝ)*starW (labels b x) T
  let q := fun T : Key=>(weight T:ℝ)*tau p (roots b x (pivot T) T) (x (pivot T))
  have odd : p≠2 := by omega
  have pp : (0:ℝ)<p := Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have point (T : Key) (m : T∈allTerms) :
      |f T-(if T∈active then q T else 0)|≤|(weight T:ℝ)|/(p:ℝ) := by
    by_cases a : T∈active
    · rw [ite_eq_left a]
      have e := starW_eq_tau (labels_inj hb good) (pivot_mem (show T∈group (pivot T) from mem_filter.mpr ⟨a,rfl⟩))
      change starW (labels b x) T=tau p (roots b x (pivot T) T) (x (pivot T))-_ at e
      unfold f q
      by_cases even : Even T.card
      · rw [ite_eq_left even] at e
        rw [e,show (weight T:ℝ)*(tau p (roots b x (pivot T) T) (x (pivot T))-1/p)-
          (weight T:ℝ)*tau p (roots b x (pivot T) T) (x (pivot T))= -(weight T:ℝ)/p by ring,
          abs_div,abs_neg,abs_of_pos pp]
      · rw [ite_eq_right even,sub_zero] at e
        rw [e,sub_self,abs_zero]
        positivity
    · rw [ite_eq_right a,sub_zero]
      by_cases var : T.toRight.Nonempty
      · have hcard : T.card<3 := by by_contra! n;exact a (mem_filter.mpr ⟨m,var,n⟩)
        have ne : T.Nonempty := by obtain ⟨j,k⟩:=var;exact ⟨.inr j,mem_toRight.mp k⟩
        have split : T.card=1 ∨ T.card=2 := by have:=card_pos.mpr ne;omega
        rw [show f T=_ from rfl,abs_mul]
        rcases split with one|two
        · obtain ⟨j,e⟩:=card_eq_one.mp one
          rw [e,starW_singleton odd,abs_zero,mul_zero];positivity
        · obtain ⟨j,k,jk,e⟩:=card_eq_two.mp two
          rw [e,starW_pair odd (labels_inj hb good) jk]
          simp [abs_of_pos pp,div_eq_mul_inv]
      · simp [f,pure_zero T var]
  rw [delta_eq h3,grouped]
  have sub : active⊆allTerms := filter_subset .. 
  have filt : allTerms.filter (fun T=>T∈active)=active := by ext T;simp only [mem_filter,and_iff_right_iff_imp];exact fun n=>sub n
  change |(∑T∈allTerms,f T)-∑T∈active,q T|≤_
  rw [←filt,Finset.sum_filter,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum point).trans
  rw [←sum_div]
  apply div_le_div_of_nonneg_right _ pp.le
  exact_mod_cast l1_bound allTerms

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Marginal
