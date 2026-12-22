module

public import Supplement.SelectedUpperRootHighUpper
public import Supplement.HighRootActive
public import Sarkozy.PartVLaws.RootSpectral

/-! Physical LL20 and LL22 root caps above the two terminal thresholds.
The remaining estimates are restricted to bounded prime ranges. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame

open Sarkozy.Labellings Sarkozy.SpectralC Sarkozy.Spectral Sarkozy.UpperCapsPaper Sarkozy.BlockAdapter
  Sarkozy.BlockInputs Sarkozy.PartV Sarkozy.FiveType.TwoCoord
open scoped InnerProductSpace

def RemainingHighRoot : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p%4=3 → ∀ (h : 2^52 ≤ p), p < 2^66 →
    let row := highRow (activeHigh p h)
    CapPrime .LL20 row.g row.B p

def RemainingLayer : Prop :=
  ∀ (k : Fin 310) (p : ℕ) [Fact p.Prime], p%4=3 → (bandOf k).1 ≤ p → p < (bandOf k).2 → p < 2^67 →
    let row := params k .layer
    UpLayerCutCap .L .L row.g row.B p

private theorem chamber_prices : ∀ j : Fin 9, (109:ℚ) ≤ (highRow j).g ∧ (178000:ℚ) ≤ (highRow j).B := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem layer_prices : ∀ k : Fin 310, (44:ℚ) ≤ (params k .layer).g ∧ (42500:ℚ) ≤ (params k .layer).B := by decide +kernel

theorem cap_at (c : Cut) {p : ℕ} [Fact p.Prime] (w : Target.Weil) (m : Target.MovingRoot) (f : Target.FourCycle)
    (hp3 : p%4=3) (hp : lowerAnchor c ≤ p) {g B : ℚ}
    (hprices : (lowerPrice c:ℚ) ≤ g ∧ (upperPrice c:ℚ) ≤ B)
    (hne : (injLabellings (ZMod p) (physical c).G).Nonempty) (v : Space c p) :
    -((g:ℝ)*(Real.sqrt p)⁻¹)*‖v‖^2 ≤ ⟪v,cutOp (physical c) hne v⟫_ℝ ∧
      ⟪v,cutOp (physical c) hne v⟫_ℝ ≤ (1+(B:ℝ)/p)*‖v‖^2 := by
  have h64 := (anchor64 c).trans hp
  constructor
  · apply le_trans _ (high_lower c hp (weilBound_of_target w p (by omega)) (DLK.fourCycleBound f (by omega)) hne hp3 v)
    have hg : (lowerPrice c:ℝ) ≤ (g:ℝ) := by exact_mod_cast hprices.1
    exact mul_le_mul_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_right hg (inv_nonneg.mpr (Real.sqrt_nonneg _)))) (sq_nonneg _)
  · apply (high_upper c hp hp3 w m f hne v).trans
    have hB : (upperPrice c:ℝ) ≤ (B:ℝ) := by exact_mod_cast hprices.2
    exact mul_le_mul_of_nonneg_right (add_le_add_right (div_le_div_of_nonneg_right hB (Nat.cast_nonneg p)) 1) (sq_nonneg _)

theorem high_of_remaining (w : Target.Weil) (m : Target.MovingRoot) (f : Target.FourCycle) (rest : RemainingHighRoot) : HighRootPrimeEstimates := by
  intro p hp hp3 hlo
  by_cases hhi : 2^66 ≤ p
  · exact cap_at .chamber w m f hp3 hhi (chamber_prices (activeHigh p hlo))
  · exact rest p hp3 hlo (by omega)

theorem layer_of_remaining (w : Target.Weil) (m : Target.MovingRoot) (f : Target.FourCycle) (rest : RemainingLayer) :
    ∀ (k : Fin 310) (p : ℕ) [Fact p.Prime], p % 4 = 3 → (bandOf k).1 ≤ p → p < (bandOf k).2 →
      UpLayerCutCap .L .L (params k .layer).g (params k .layer).B p := by
  intro k p _ hp3 hlo hhi
  by_cases ha : 2^67 ≤ p
  · exact cap_at .layer w m f hp3 ha (layer_prices k)
  · exact rest k p hp3 hlo hhi (by omega)

end Sarkozy.RecordInduction.UpperPrime.RootFrame
