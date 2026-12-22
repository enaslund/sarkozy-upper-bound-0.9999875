module

public import Supplement.SelectedUpperRowReservedFoldPin
public import Supplement.SelectedUpperRowReservedFoldRetained
public import Supplement.SelectedUpperRowReservedFoldTransfer

/-! The actual physical reserved fold-field matching covariance at every upper band. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.FiveType.TwoCoord Sarkozy.PartV Sarkozy.PartVLaws
open Sarkozy.Labellings Sarkozy.UpperRecords Sarkozy.BlockRows Sarkozy.BlockInputs Sarkozy.Peyre
variable {p : ℕ} [Fact p.Prime]

theorem physical_matching (k : Fin 310) (hp : (bandOf k).1≤p) (h3 : p%4=3)
    (W : WeilBound (ZMod p)) (n : TailNonempty p) (b : X p) (hb : (nuOf (E n)).weight b≠0) :
    FormBound (nubOf (E n) b) (matchCov (kernelOf (E n) (E n) b))
      (min ((((entry k).prices false .F).cE:ℝ)) ((bandRes k .F).h:ℝ)*(√(p:ℝ))⁻¹) := by
  let r := (√(p:ℝ))⁻¹
  have h0 := (RowFoldE.band_prices k).1.trans hp
  apply Blocks.FormBound.mono (matching_of_corr n b hb (show 0≤2*r+20*r^2 from by dsimp [r]; positivity) ?_)
    (matching_price k hp)
  intro t ht μ c hμ f g hf hg
  have H := FoldProduct.corr_of_pair h0 h3 W t ht μ c hμ (pair_corr h0 h3 W t) f g hf hg
  exact H.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (triple_rate h0)
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

end Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold
