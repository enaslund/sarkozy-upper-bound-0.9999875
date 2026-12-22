module

public import Supplement.PhysicalUpperSoftNineNormalized
public import Sarkozy.BlockInputs.UpperLayer
public import Supplement.DenseCutKernel

/-! The old signed dense kernel is the cut kernel of the original
two-layer field graph, in the very same coordinates used for softening. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
open Finset Sarkozy.Cuts Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVRecords Sarkozy.BlockAdapter Sarkozy.BlockInputs
open Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralD.StarMatrix

noncomputable abbrev spec (k : Fin 3) := upFieldLayer (st k).1.field (st k).2.field
noncomputable def cutChart (k : Fin 3) : I ≃ (spec k).cut.Half :=
  (halfChart k).trans (upHalfEquiv _ _ _ (fieldGraph_upSwap _ _)).symm

private theorem chart_sign (k : Fin 3) : ∀ i j,old k i j=(((spec k).sgn (cutChart k i) (cutChart k j)):ℚ) := by
  fin_cases k <;> decide +kernel

variable {p : ℕ} [Fact p.Prime] {k : Fin 3}

theorem old_cut_kernel (h3 : p%4=3) (x y : (spec k).cut.Half → ZMod p) :
    channelH (old k) (x ∘ cutChart k) (y ∘ cutChart k)=(2:ℝ)^(spec k).mcross*(spec k).cutK x y := by
  apply Hdense_eq_cutK (spec k) (cutChart k) _ _ h3
  intro i j
  have h := congrArg (fun q : ℚ => (q:ℝ)) (chart_sign k i j)
  simpa only [Rat.cast_intCast] using h

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
