module

public import Supplement.SelectedOrdinaryLayerBaseChange
public import Supplement.SelectedUpperRowOrdinaryLayerFeatures

/-! Each squared row of the one-coordinate character covariance has total
at most its pin-density multiplier. This retains the finite-prime high-arm saving. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Base
open Finset Sarkozy.Labellings Sarkozy.ExtractionK Sarkozy.JointRows Sarkozy.JointRows.StarOps
  Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows.PaleyGauss
variable {p : ℕ} [Fact p.Prime]

theorem squared_row (h3 : p%4=3) (ν : FiniteLaw (ZMod p)) {k : ℝ} (dens : ∀v,ν.weight v≤k/p) (t : ZMod p) :
    ∑v,(gam ν t v)^2≤k := by
  let h := gam ν t
  let a := phi ν t
  let b (x : ZMod p) := ∑v,h v*phi ν v x
  let S := ∑v,(h v)^2
  have s0 : 0≤S := sum_nonneg fun _ _=>sq_nonneg _
  have k0 : 0≤k := by
    have e := (ν.nonneg 0).trans (dens 0)
    rwa [le_div_iff₀ (Nat.cast_pos.mpr (Fact.out:p.Prime).pos),zero_mul] at e
  have corr : ip ν a b=S := by
    unfold ip b
    simp only [FiniteLaw.expect,mul_sum]
    rw [sum_comm]
    change (∑i,∑j, ν.weight j*(a j*(h i*phi ν i j)))=∑v,(h v)^2
    apply sum_congr rfl;intro i _
    have q : h i=∑j,ν.weight j*(a j*phi ν i j) := rfl
    calc
      _= (∑j,ν.weight j*(a j*phi ν i j))*h i := by
        rw [sum_mul];apply sum_congr rfl;intro j _;ring
      _=h i^2 := by rw [←q,sq]
  have aa : nrm ν a^2≤1 := by rw [←ip_self_eq];exact gam_self_le_one ν t
  have bb : nrm ν b^2≤k*S := by
    have q := gam_quad_le h3 ν dens h
    rw [gam_quad] at q
    rw [←ip_self_eq]
    simpa only [b,ip,S,←sq] using q
  have q := pow_le_pow_left₀ (abs_nonneg (ip ν a b)) (abs_ip_le ν a b) 2
  rw [sq_abs,corr,mul_pow] at q
  have z := q.trans (mul_le_mul aa bb (sq_nonneg _) zero_le_one)
  rw [one_mul] at z
  change S≤k
  by_cases zero : S=0
  · exact zero ▸ k0
  · have s1 : 0<S := lt_of_le_of_ne s0 (Ne.symm zero)
    rw [sq] at z
    exact le_of_mul_le_mul_right z s1

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Base
