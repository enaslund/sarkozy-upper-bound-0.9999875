module

public import Supplement.PhysicalUpperLineNeumannGate

/-! A 224-term Neumann correction on the actual residual, allowing a
one-per-thousand departure of each raw marginal from the old marginal. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.LE
set_option exponentiation.threshold 2048
open Sarkozy.F7Repair Sarkozy.Recentering Sarkozy.UpperComparison

theorem dense224_price {e : ℝ} (he : e ≤ 1/800) :
    2*denseFN 224 (1/1000) (2^720) (1/4) e < 1 := by
  calc
    _ ≤ 2*denseFN 224 (1/1000) (2^720) (1/4) (1/800) := by
      unfold denseFN
      gcongr
    _ < 1 := by norm_num [denseFN]

noncomputable def InvariantEstimates.of_dense224 {X : Type*} [Fintype X] (ν : FiniteLaw (X × X)) (m : FiniteLaw X)
    (left : ∀ x, |m.weight x-mX ν x| ≤ (1/1000)*mX ν x)
    (right : ∀ z, |m.weight z-mY ν z| ≤ (1/1000)*mY ν z)
    (contract : ∀ g ∈ rightSpace ν m, nrm (resX ν) (condA ν g) ≤ (1/4)*nrm (resY ν) g)
    (density : ∀ x z, ν.weight (x,z) ≤ (2^720:ℝ)^2*mX ν x*mY ν z) : InvariantEstimates ν m := by
  refine {
    U := 1/1000
    K := 2^720
    ρ := 1/4
    N := 224
    N_pos := by decide
    K_nonneg := by positivity
    ρ_nonneg := by norm_num
    ρ_lt := by norm_num
    density_left := left
    density_right := right
    contract := contract
    density_sup := density
    gate := ?_ }
  apply dense224_price
  have residual := Nine.Soft.Stars.Insertion.residual_of_deficits ν m (by norm_num : (0:ℝ) ≤ 1/1000)
    (by norm_num : (0:ℝ) ≤ 1/4) (fun x => ⟨left x,right x⟩)
  exact residual.trans_eq (by norm_num)

end Sarkozy.RecordInduction.UpperRepair.LE
