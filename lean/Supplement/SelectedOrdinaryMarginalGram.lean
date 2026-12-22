module

public import Supplement.SelectedOrdinaryMarginalData

/-! The leading variance is precisely 26712. The finite computation evaluates intersections
of physical column neighbourhoods before forming the signed Gram sum. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Marginal
open Finset Sarkozy.JointRows

def common (d f : Bool) (j k : I) := ((N d j∩N f k).powerset).filter
  fun T=>T.toRight.Nonempty ∧ 3≤T.card
def gram (d f : Bool) (j k : I) : ℤ := ∑T∈common d f j k,term d j T*term f k T

private theorem gram_eq (d f : Bool) (j k : I) :
    (∑T∈active,term d j T*term f k T)=gram d f j k := by
  symm
  apply sum_subset
  · intro T mem
    obtain ⟨sub,h⟩:=mem_filter.mp mem
    have left := (subset_inter_iff.mp (mem_powerset.mp sub)).1
    exact mem_filter.mpr ⟨subset_all d j (mem_powerset.mpr left),h⟩
  intro T a no
  have h := (mem_filter.mp a).2
  have fail : ¬(T⊆N d j ∧ T⊆N f k) := by
    simpa only [common,mem_filter,mem_powerset,subset_inter_iff,h,and_true] using no
  by_cases left : T⊆N d j
  · rw [term_zero (fun val=>fail ⟨left,val⟩),mul_zero]
  · rw [term_zero left,zero_mul]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem gram_total : (∑j,∑k,(gram true true j k-gram true false j k-gram false true j k+gram false false j k))=26712 := by decide +kernel

theorem total_square : (∑T∈active,weight T^2)=26712 := by
  have point (T : Key) : weight T^2 = ∑j,∑k,
      (term true j T*term true k T-term true j T*term false k T-term false j T*term true k T+term false j T*term false k T) := by
    unfold weight
    rw [sq,sum_mul_sum]
    exact sum_congr rfl fun j _=>sum_congr rfl fun k _=>by ring
  simp_rw [point]
  rw [sum_comm]
  rw [←gram_total]
  apply sum_congr rfl;intro j _
  rw [sum_comm]
  apply sum_congr rfl;intro k _
  simp only [sum_add_distrib,sum_sub_distrib,gram_eq]

theorem total_pivots : (∑i,squarePrice i)=26712 := by
  simp only [squarePrice,group,sum_filter]
  rw [sum_comm]
  simpa only [sum_ite_eq,mem_univ,ite_true] using total_square

theorem square_nonneg (i : I) : 0 ≤ squarePrice i := sum_nonneg fun _ _=>sq_nonneg _
theorem square_le (i : I) : squarePrice i ≤ 26712 := by
  rw [←total_pivots]
  exact single_le_sum (fun j _=>square_nonneg j) (mem_univ i)

theorem term_abs (d : Bool) (j : I) (T : Key) : |term d j T|≤1 := by
  have h (i : V) : |sig d j i|≤1 := by
    cases i with
    | inl i =>
      change |pinSign i j|≤1
      rcases signs false i j with h|h|h <;> change pinSign i j=_ at h <;> rw [h] <;> decide
    | inr i =>
      rcases signs d i j with h|h|h <;> change |matrix d i j|≤1 <;> rw [h] <;> decide
  unfold term
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _=>abs_nonneg _) (fun i _=>h i)

theorem weight_abs (T : Key) : |weight T|≤24 := by
  apply (abs_sum_le_sum_abs ..).trans
  calc _ ≤ ∑_j : I,(2:ℤ) := sum_le_sum fun j _=>(abs_sub ..).trans (by linarith only [term_abs true j T,term_abs false j T])
       _ = _ := by norm_num

theorem l1_bound (S : Finset Key) : ∑T∈S,|weight T| ≤ 410000000 := by
  have n : S.card≤16777216 := (card_le_univ S).trans_eq (by simp [Key,V,Fintype.card_finset,Fintype.card_sum])
  calc _ ≤ ∑_T∈S,(24:ℤ) := sum_le_sum (fun T _=>weight_abs T)
       _ ≤ _ := by simp only [sum_const,nsmul_eq_mul];omega

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Marginal
