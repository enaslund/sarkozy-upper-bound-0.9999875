module

public import Supplement.SelectedUpperRowOrdinaryLayerPhysical
public import Supplement.SelectedOrdinarySparseScalar

/-! The selected ordinary L matching and folded covariances above 10^60.
The signed sparse Gram computation, the true exterior laws, and all 310
printed rational price comparisons enter these two statements. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer
open Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.FiveType.TwoCoord Sarkozy.Labellings
  Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperRecords Sarkozy.BlockRows Sarkozy.BlockInputs
variable {p : ℕ} [Fact p.Prime]

theorem selected_matching (k : Fin 310) (hp : cutoff≤p) (h3 : p%4=3) (W : WeilBound (ZMod p))
    (n : TailNonempty p) (b : X p) (hb : (nuOf (E n)).weight b≠0) :
    FormBound (nubOf (E n) b) (matchCov (kernelOf (E n) (E n) b))
      (min (((entry k).prices true .L).cE:ℝ) ((bandOrd k .L).h:ℝ)*(√(p:ℝ))⁻¹) := by
  apply FormBound.mono (physical_match_of_frame hp h3 W (scalar h3 false) n b hb)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (prices k).1

theorem selected_fold (k : Fin 310) (hp : cutoff≤p) (h3 : p%4=3) (W : WeilBound (ZMod p))
    (n : TailNonempty p) (b : X p) (hb : (nuOf (E n)).weight b≠0) :
    FormBound (nubOf (E n) b) (foldCov (nubOf (E n) b) (foldUnit (E n) (F n) b))
      ((((entry k).prices true .L).cF:ℝ)*(√(p:ℝ))⁻¹) := by
  apply FormBound.mono (physical_fold_of_frame hp h3 W (scalar h3 true) n b hb)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (prices k).2

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer
