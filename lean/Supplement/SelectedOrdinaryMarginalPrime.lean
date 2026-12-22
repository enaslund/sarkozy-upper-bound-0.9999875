module

public import Supplement.SelectedOrdinaryLayerBaseChange

/-! Numeric scale of the sharpened ordinary two-layer marginal bound. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Marginal

abbrev floor : ℕ := 10^24

theorem floor_low {p : ℕ} (hp : floor≤p) : 10^14≤p := (by norm_num [floor] : 10^14≤floor).trans hp

theorem floor_sqrt {p : ℕ} (hp : floor≤p) : (10:ℝ)^12≤√(p:ℝ) := by
  apply (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr
  have h : (10:ℝ)^24≤p := by exact_mod_cast hp
  linarith only [h]

theorem floor_rate {p : ℕ} (hp : floor≤p) : (√(p:ℝ))⁻¹≤1/10^12 := by
  rw [←one_div];exact one_div_le_one_div_of_le (by norm_num) (floor_sqrt hp)

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Marginal
