module

public import Supplement.PhysicalUpperLineDenseVisibleNorms
public import Supplement.PhysicalUpperLineDenseRebates
public import Supplement.PhysicalUpperLineDenseMixtureIFullGram
public import Supplement.PhysicalUpperLineDenseMixtureIIFullGram
public import Supplement.PhysicalUpperLineDenseELFullGram
public import Supplement.PhysicalUpperLineDenseMixtureIFull
public import Supplement.PhysicalUpperLineDenseMixtureIIFull
public import Supplement.PhysicalUpperLineDenseELFull

/-! The six full coefficient norms in the §26a dense-merge table. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge
open Sarkozy.SpectralC Nine.Soft

theorem full_norm (v : Fin 3) (sk : Bool) :
    NormLe (fun i j => full (data v false) sk i j) (cap v false sk : ℝ) := by
  fin_cases v
  · exact norm_of_tables 0 false sk _ _ (MixtureIFull.gram_checked sk) MixtureIFull.delta_checked
      (MixtureIFull.positive sk)
  · exact norm_of_tables 1 false sk _ _ (MixtureIIFull.gram_checked sk) MixtureIIFull.delta_checked
      (MixtureIIFull.positive sk)
  · exact norm_of_tables 2 false sk _ _ (ELFull.gram_checked sk) ELFull.delta_checked
      (ELFull.positive sk)

theorem coefficient_norm (v : Fin 3) (vis sk : Bool) :
    NormLe (fun i j => full (data v vis) sk i j) (cap v vis sk : ℝ) := by
  cases vis
  · exact full_norm v sk
  · exact visible_norm v sk

end Sarkozy.RecordInduction.UpperRepair.DenseMerge
