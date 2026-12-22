module

public import Supplement.SelectedOrdinaryPrincipalTally

/-! Each physical center contributes at most the sixteen subsets of its four
old pins to the absolute coefficient mass of an exterior support. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Principal
open Finset Sarkozy.JointRows Sarkozy.ExtractionK

private theorem pin_bound : ∀i j, |pinSign i j|≤1 := by decide +kernel

theorem old_charge (U : Finset I) (j : I) : |pinSignProd j U|≤ if U⊆old j then 1 else 0 := by
  split_ifs with sub
  · exact abs_pow_factor _ fun i=>pin_bound i j
  · have z : pinSignProd j U=0 := by by_contra nz;exact sub (subset_old nz)
    rw [z,abs_zero]

theorem pinMass_le (T : Finset I) : pinMass T≤16*absMass T := by
  have one (j : I) : ∑U∈activePins T,|pinSignProd j U|≤16 := by
    apply (sum_le_sum (s:=activePins T) (fun U _=>old_charge U j)).trans
    simp only [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (card_le_card (show ((activePins T).filter fun U=>U⊆old j)⊆(old j).powerset by
      intro U m;exact mem_powerset.mpr (mem_filter.mp m).2)).trans_eq (by rw [card_powerset,old_card];decide)
  unfold pinMass absMass
  have point (U : Finset I) : |weight T U| ≤ ∑j, |alpha T j*pinSignProd j U| := by
    rw [weight_eq];exact abs_sum_le_sum_abs ..
  apply (sum_le_sum (s:=activePins T) (fun U _=>point U)).trans
  simp only [abs_mul]
  rw [sum_comm,mul_sum]
  apply sum_le_sum;intro j _
  rw [←mul_sum,mul_comm (16:ℤ)]
  exact mul_le_mul_of_nonneg_left (one j) (abs_nonneg _)

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Principal
