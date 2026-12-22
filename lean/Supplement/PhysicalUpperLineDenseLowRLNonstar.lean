module
public import Supplement.PhysicalUpperLineDenseLowMasks
public import Supplement.FourCycleElementary
public import Supplement.PhysicalUpperLineDenseLowELReceipt

/-! The two exhaustive softened receipts installed on the actual five signed
physical coefficient matrices, including the padded zero edges. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low
open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.Extraction Sarkozy.ExtractionK
open Sarkozy.Labellings Sarkozy.Recentering Sarkozy.Cuts WeakExtraction

variable {p : ℕ} [Fact p.Prime]

theorem softened_RL (a : Fin 4) (hp : 2^47≤p) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G (isRL 2))).Nonempty) (f g : (I→ZMod p)→ℝ) :
    |High.form (halfLaw hn) (nonstar (component 2 a)) f g|≤(2007000/(p:ℝ))*nrm (halfLaw hn) f*nrm (halfLaw hn) g := by
  have c:=Forest.softened_of_tree 2 a hp w (DLK.fourCycleBound DLK.Incidence.fourCycle (by omega)) hn Forest.EL.tail0 Forest.EL.good0 f g
  rw [Forest.EL.total] at c
  exact c.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg p)) (nrm_nonneg ..)) (nrm_nonneg ..))

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low
