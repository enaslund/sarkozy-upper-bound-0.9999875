module

public import Supplement.SelectedOrdinaryMarginalMass
public import Supplement.SelectedOrdinaryMarginalStrands
public import Supplement.SelectedOrdinaryMarginalRankPrices

/-! The absolute coefficient and its total mass for one fixed matching or folded physical column. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Column
open Finset Sarkozy.SecondOrder Sarkozy.Target Marginal

abbrev coeff (d : Bool×I) (T : Key) : ℤ := term d.1 d.2 T
noncomputable def L (d : Bool×I) (i : I) : ℝ := ∑T∈Marginal.group i,|(coeff d T:ℝ)|

theorem site (d : Bool×I) (i : I) : L d i≤512 := by
  change (∑T∈Marginal.group i,|(term d.1 d.2 T:ℝ)|)≤512
  have h := column_pivot i d.1 d.2
  have B : (∑T∈Marginal.group i,|term d.1 d.2 T|)≤512 := h.trans (by split_ifs <;> decide)
  exact_mod_cast B

theorem total_set (d : Bool×I) (G : Finset Key) : (∑T∈G,|coeff d T|)≤1024 := by
  let B := (N d.1 d.2).powerset
  have cap (T : Key) : |term d.1 d.2 T| ≤ if T∈B then 1 else 0 := by
    by_cases m : T∈B
    · rw [ite_eq_left m];exact term_abs d.1 d.2 T
    · rw [ite_eq_right m,term_zero (fun sub=>m (mem_powerset.mpr sub)),abs_zero]
  apply (sum_le_sum (fun T _=>cap T)).trans
  rw [sum_ite_mem,sum_const,nsmul_eq_mul,mul_one]
  have h := card_le_card (inter_subset_right (s₁:=G) (s₂:=B))
  have n : B.card≤1024 := by rw [card_powerset,degree];cases d.1 <;> decide
  exact_mod_cast h.trans n

theorem total_L (d : Bool×I) : (∑i,L d i)≤1024 := by
  simp only [L,Marginal.group,sum_filter]
  rw [sum_comm]
  simpa only [sum_ite_eq,mem_univ,ite_true] using (show (∑T∈active,|(coeff d T:ℝ)|)≤1024 by exact_mod_cast total_set d active)

theorem L_nonneg (d : Bool×I) (i : I) : 0≤L d i := sum_nonneg fun _ _=>abs_nonneg _

theorem local_a (d : Bool×I) (i : I) : (∑T : Marginal.group i,(coeff d T.val:ℝ)^2)≤L d i := by
  rw [sum_coe_sort (Marginal.group i) (fun T=>(coeff d T:ℝ)^2),L]
  apply sum_le_sum;intro T _
  have B : |(coeff d T:ℝ)|≤1 := by exact_mod_cast term_abs d.1 d.2 T
  simpa only [←sq,sq_abs,one_mul] using mul_le_mul_of_nonneg_right B (abs_nonneg (coeff d T:ℝ))

theorem local_l (d : Bool×I) (i : I) : (∑T : Marginal.group i,|(coeff d T.val:ℝ)|)=L d i :=
  sum_coe_sort (Marginal.group i) (fun T=>|(coeff d T:ℝ)|)

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Column
