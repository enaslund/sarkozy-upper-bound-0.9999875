module
public import Supplement.PhysicalUpperLineDenseLowMasks
public import Supplement.FourCycleElementary
public import Supplement.PhysicalUpperLineDenseLowLEReceipt

/-! The two exhaustive softened receipts installed on the actual five signed
physical coefficient matrices, including the padded zero edges. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low
open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.Extraction Sarkozy.ExtractionK
open Sarkozy.Labellings Sarkozy.Recentering Sarkozy.Cuts WeakExtraction

variable {p : ℕ} [Fact p.Prime]

theorem softened_LR (v : Fin 3) (a : Fin 4) (side : isRL v=false) (hp : 2^47≤p) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty) (f g : (I→ZMod p)→ℝ) :
    |High.form (halfLaw hn) (nonstar (component v a)) f g|≤(602000/(p:ℝ))*nrm (halfLaw hn) f*nrm (halfLaw hn) g := by
  have chk : Forest.LE.tail0.check (Forest.half (isRL v)) (Forest.mask (isRL v)) ∅ ∅=true := by
    rw [side]; exact Forest.LE.good0
  have c:=Forest.softened_of_tree v a hp w (DLK.fourCycleBound DLK.Incidence.fourCycle (by omega)) hn Forest.LE.tail0 chk f g
  rw [Forest.LE.total] at c
  exact c.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg p)) (nrm_nonneg ..)) (nrm_nonneg ..))

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low
