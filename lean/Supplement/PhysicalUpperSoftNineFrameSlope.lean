module

public import Supplement.PhysicalUpperSoftNineFrameEntries

/-! Sum the rounded entry prices over a certified physical feature dictionary. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Frame
open Finset Sarkozy.SpectralC Sarkozy.SpectralD.StarMatrix
open scoped BigOperators

theorem gamma_le_of_rows {p : ℕ} [Fact p.Prime] (hp : 2^47≤p) (k : Fin 3) (D : Finset (Finset I))
    (hd : D⊆supports I) (limit : ℕ) (hrows : ∀ a : I ⊕ D,rowTenth k D a ≤ 10*limit) :
    Γ p k D ≤ 1+(limit:ℝ)*rp p := by
  unfold Γ
  apply add_le_add_right
  apply sup'_le
  intro a _
  calc
    (∑ b : I ⊕ D,if a=b then 0 else price p k a b) ≤
        ∑ b : I ⊕ D, ((if a=b then 0 else priceTenth k a b : ℕ):ℝ)/10*rp p := by
          apply sum_le_sum
          intro b _
          by_cases hab : a=b
          · simp [hab]
          · simpa only [hab,ite_false] using price_rounded hp k D hd a b
    _ = (rowTenth k D a:ℝ)/10*rp p := by simp only [rowTenth,Nat.cast_sum,sum_mul,sum_div]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (radius hp).1
      apply (div_le_iff₀ (by norm_num)).mpr
      have h : (rowTenth k D a:ℝ)≤10*(limit:ℝ) := by exact_mod_cast hrows a
      linarith

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Frame
