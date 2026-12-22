module

public import Supplement.SelectedOrdinaryMarginalMass
public import Supplement.SelectedOrdinaryMarginalStrands
public import Supplement.SelectedOrdinaryMarginalRankPrices

/-! Individual matching and folded physical column coefficients. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Single
open Finset Sarkozy.SecondOrder Sarkozy.Target Marginal

def coeff (d : Bool) (T : Key) : ℤ := ∑j,term d j T
noncomputable def L (d : Bool) (i : I) : ℝ := ∑T∈Marginal.group i,|(coeff d T:ℝ)|

theorem abs_coeff (d : Bool) (T : Key) : |coeff d T|≤12 := by
  apply (abs_sum_le_sum_abs ..).trans
  calc _ ≤ ∑_j:I,(1:ℤ) := sum_le_sum fun j _=>term_abs d j T
       _ = _ := by norm_num

theorem site (d : Bool) (i : I) : L d i≤3072 := by
  have H : (∑T∈Marginal.group i,|coeff d T|)≤3072 := by
    apply (sum_le_sum (fun T _=>(abs_sum_le_sum_abs (fun j=>term d j T) univ))).trans
    rw [sum_comm]
    apply (sum_le_sum (fun j _=>column_pivot i d j)).trans
    rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,lanes]
    cases d <;> decide
  change (∑T∈Marginal.group i,|(coeff d T:ℝ)|)≤3072
  exact_mod_cast H

theorem total_set (d : Bool) (G : Finset Key) : (∑T∈G,|coeff d T|)≤12288 := by
  have col (j : I) : (∑T∈G,|term d j T|)≤1024 := by
    let B := (N d j).powerset
    have cap (T : Key) : |term d j T| ≤ if T∈B then 1 else 0 := by
      by_cases m : T∈B
      · rw [ite_eq_left m];exact term_abs d j T
      · rw [ite_eq_right m,term_zero (fun sub=>m (mem_powerset.mpr sub)),abs_zero]
    apply (sum_le_sum (fun T _=>cap T)).trans
    rw [sum_ite_mem,sum_const,nsmul_eq_mul,mul_one]
    have h := card_le_card (inter_subset_right (s₁:=G) (s₂:=B))
    have n : B.card≤1024 := by rw [card_powerset,degree];cases d <;> decide
    exact_mod_cast h.trans n
  apply (sum_le_sum (fun T _=>(abs_sum_le_sum_abs (fun j=>term d j T) univ))).trans
  rw [sum_comm]
  calc _ ≤ ∑_j:I,(1024:ℤ) := sum_le_sum fun j _=>col j
       _ = _ := by norm_num

theorem total_L (d : Bool) : (∑i,L d i)≤12288 := by
  simp only [L,Marginal.group,sum_filter]
  rw [sum_comm]
  simpa only [sum_ite_eq,mem_univ,ite_true] using (show (∑T∈active,|(coeff d T:ℝ)|)≤12288 by exact_mod_cast total_set d active)

theorem L_nonneg (d : Bool) (i : I) : 0≤L d i := sum_nonneg fun _ _=>abs_nonneg _

theorem local_a (d : Bool) (i : I) : (∑T : Marginal.group i,(coeff d T.val:ℝ)^2)≤12*L d i := by
  rw [sum_coe_sort (Marginal.group i) (fun T=>(coeff d T:ℝ)^2),L,mul_sum]
  apply sum_le_sum;intro T _
  have B : |(coeff d T:ℝ)|≤12 := by exact_mod_cast abs_coeff d T
  simpa only [←sq,sq_abs] using mul_le_mul_of_nonneg_right B (abs_nonneg (coeff d T:ℝ))

theorem local_l (d : Bool) (i : I) : (∑T : Marginal.group i,|(coeff d T.val:ℝ)|)=L d i :=
  sum_coe_sort (Marginal.group i) (fun T=>|(coeff d T:ℝ)|)

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Single
