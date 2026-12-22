module

public import Supplement.SelectedOrdinarySparseGram
public import Supplement.SelectedOrdinarySparseTally

/-! Transfer the exact finite tallies to the physical coefficients of both star forms. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Sparse
open Finset Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.JointRows.PaleyGauss
variable {p : ℕ} [Fact p.Prime]

noncomputable def major (tr d : Bool) (i : I) (T : Finset I) : ℝ :=
  if T⊆neighbors tr d i then 4*(arm T:ℝ) else 0

theorem directed_abs (tr d : Bool) (i j : I) : |(directed tr d i j:ℝ)|=
    if j∈neighbors tr d i then 1 else 0 := by
  have h : directed tr d i j=0 ∨ directed tr d i j=1 ∨ directed tr d i j= -1 := by
    cases tr
    · exact signs d i j
    · exact signs d j i
  rcases h with h|h|h <;> norm_num [neighbors,h]

theorem products (tr d : Bool) (i : I) (T : Finset I) :
    |∏j∈T,(directed tr d i j:ℝ)|=if T⊆neighbors tr d i then 1 else 0 := by
  rw [abs_prod]
  by_cases h : T⊆neighbors tr d i
  · rw [ite_eq_left h]
    exact prod_eq_one fun j hj=>(directed_abs tr d i j).trans (ite_eq_left (h hj))
  · rw [ite_eq_right h]
    obtain ⟨j,hj,hn⟩ := not_subset.mp h
    exact prod_eq_zero hj ((directed_abs tr d i j).trans (ite_eq_right hn))

theorem a_major (h3 : p%4=3) (d : Bool) (i : I) (T : Finset I) : |aR p d i T|=major false d i T := by
  have h := products false d i T
  change |∏j∈T,coeff d i j|=_ at h
  have pos : (0:ℝ)≤arm T := by unfold arm;split <;> norm_num
  simp only [aR,rowParityCoef,abs_mul,abs_pow,PaleyGauss.chiR,chi_neg_one h3,Int.cast_neg,
    Int.cast_one,abs_neg,abs_one,one_pow,one_mul,h,abs_of_nonneg pos,major]
  split <;> norm_num

theorem b_major (d : Bool) (i : I) (T : Finset I) : |bR d i T|=major true d i T := by
  have h := products true d i T
  change |∏j∈T,coeff d j i|=_ at h
  have pos : (0:ℝ)≤arm T := by unfold arm;split <;> norm_num
  simp only [bR,coefB,abs_mul,h,abs_of_nonneg pos,major]
  split <;> norm_num

theorem major_dot (tr d : Bool) (i j : I) :
    (∑T∈J,major tr d i T*major tr d j T)=(armDot tr d i j:ℝ) := by
  let S := neighbors tr d i ∩ neighbors tr d j
  have eq (T : Finset I) : major tr d i T*major tr d j T=
      if T⊆S then (16:ℝ)*(arm T:ℝ)^2 else 0 := by
    simp only [major,S,subset_inter_iff]
    split_ifs <;> simp_all
    ring
  have sub : J.filter (fun T=>T⊆S)=commonSets tr d i j := by
    ext T
    simp only [mem_filter,J,mem_sets2,commonSets,mem_powerset,S,and_comm]
  simp_rw [eq]
  rw [←sum_filter,sub]
  simp only [armDot,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]

theorem edge_rows (d : Bool) (i : I) : (∑j,mask univ (fun a b=>dR d b a) i j)≤(edgeCap d:ℝ) := by
  have gr (i j : I) : gram univ (fun a b=>dR d b a) i j=(edgeDot d i j:ℝ) := by
    simp only [gram,dR,coeff,edgeDot,Int.cast_sum,Int.cast_mul,Int.cast_ofNat]
    exact sum_congr rfl fun k _=>by ring
  have m (j : I) : mask univ (fun a b=>dR d b a) i j=
      ((if overlap i j then |edgeDot d i j| else 0:ℤ):ℝ) := by
    unfold mask;rw [gr];split <;> simp
  simp only [m,←Int.cast_sum]
  exact_mod_cast edge_tally d i

theorem arm_rows (tr d : Bool) (A : I→Finset I→ℝ) (eq : ∀i T,|A i T|=major tr d i T) (i : I) :
    (∑j,mask J A i j)≤(armCap d:ℝ) := by
  have cmp (j : I) : mask J A i j≤((if overlap i j then armDot tr d i j else 0:ℤ):ℝ) := by
    unfold mask
    split
    · apply (abs_sum_le_sum_abs ..).trans
      simp only [abs_mul,eq,major_dot];exact le_rfl
    · norm_num
  have bd := sum_le_sum (fun j (_:j∈(univ:Finset I))=>cmp j)
  apply bd.trans
  simpa only [←Int.cast_sum,Int.cast_le] using (show ((∑j,if overlap i j then armDot tr d i j else 0:ℤ):ℝ)≤armCap d by exact_mod_cast arm_tally tr d i)

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Sparse
