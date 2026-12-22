module

public import Supplement.SelectedOrdinaryMarginalMass

/-! Rational prices for the first and second moving-root moments on a four-pin cell. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Marginal
open Finset Sarkozy.Target Sarkozy.SecondOrder

private theorem abs_le_sq (z : ℤ) : |z|≤z^2 := by
  by_cases nz : z=0
  · simp [nz]
  have h : (1:ℤ)≤|z| := by have pos := abs_pos.mpr nz;omega
  simpa only [mul_one,←sq,sq_abs] using mul_le_mul_of_nonneg_left h (abs_nonneg z)

theorem linear_le_square (i : I) : (∑T : group i,|(weight T.val:ℝ)|)≤(squarePrice i:ℝ) := by
  have q : (∑T : group i,|weight T.val|) ≤ squarePrice i := by
    rw [sum_coe_sort (group i) (fun T=>|weight T|)]
    exact sum_le_sum fun T _=>abs_le_sq (weight T)
  exact_mod_cast q

theorem square_mass (i : I) : (∑T : group i,(weight T.val:ℝ)^2)=(squarePrice i:ℝ) := by
  rw [sum_coe_sort (group i) (fun T=>(weight T:ℝ)^2)]
  simp only [squarePrice,Int.cast_sum,Int.cast_pow]

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Marginal
