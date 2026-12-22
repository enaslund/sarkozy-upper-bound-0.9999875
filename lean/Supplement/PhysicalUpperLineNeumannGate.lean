module

public import Supplement.PhysicalUpperSoftNinePositiveRepair

/-! A uniform sufficient Neumann test for the dense merge correction.
Using 256 terms absorbs the coarse joint-density constant while retaining
the residual computed from the two actual marginal deficits. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.LE

set_option exponentiation.threshold 2048

open Sarkozy.F7Repair Sarkozy.Recentering Sarkozy.UpperComparison

/-- At the chosen length the tail coefficient contains the factor `2⁻³⁰²`.
The leading contribution to twice the potential bound is `1/2`. -/
theorem dense256_price {e : ℝ} (he : e ≤ 5/8192) :
    2*denseFN 256 (1/2048) (2^720) (1/4) e ≤ 1/2 + 1/(768*2^302) := by
  calc
    _ ≤ 2*denseFN 256 (1/2048) (2^720) (1/4) (5/8192) := by
      unfold denseFN
      gcongr
    _ = _ := by norm_num [denseFN]

variable {X : Type*} [Fintype X] (ν : FiniteLaw (X × X)) (m : FiniteLaw X)

/-- A sufficient four-inequality interface on the uncorrected pair. The
pointwise deviations also supply the required support inclusions. -/
noncomputable def InvariantEstimates.of_dense256
    (left : ∀ x, |m.weight x-mX ν x| ≤ (1/2048)*mX ν x)
    (right : ∀ z, |m.weight z-mY ν z| ≤ (1/2048)*mY ν z)
    (contract : ∀ g ∈ rightSpace ν m, nrm (resX ν) (condA ν g) ≤ (1/4)*nrm (resY ν) g)
    (density : ∀ x z, ν.weight (x,z) ≤ (2^720:ℝ)^2*mX ν x*mY ν z) : InvariantEstimates ν m := by
  refine {
    U := 1/2048
    K := 2^720
    ρ := 1/4
    N := 256
    N_pos := by decide
    K_nonneg := by positivity
    ρ_nonneg := by norm_num
    ρ_lt := by norm_num
    density_left := left
    density_right := right
    contract := contract
    density_sup := density
    gate := ?_ }
  have residual := Nine.Soft.Stars.Insertion.residual_of_deficits ν m (by norm_num : (0:ℝ) ≤ 1/2048)
    (by norm_num : (0:ℝ) ≤ 1/4) (fun x => ⟨left x,right x⟩)
  have he : residualCap ν m (1/4) ≤ 5/8192 := residual.trans_eq (by norm_num)
  exact (dense256_price he).trans_lt (by norm_num)

end Sarkozy.RecordInduction.UpperRepair.LE
