module

public import Supplement.PhysicalUpperLineDenseCertificate
public import Supplement.PhysicalUpperLineDenseMixtureIVisibleGram
public import Supplement.PhysicalUpperLineDenseMixtureIIVisibleGram
public import Supplement.PhysicalUpperLineDenseELVisibleGram
public import Supplement.PhysicalUpperLineDenseMixtureIVisible
public import Supplement.PhysicalUpperLineDenseMixtureIIVisible
public import Supplement.PhysicalUpperLineDenseELVisible

/-! The six visible coefficient norms in the §26a dense-merge table. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge
open Sarkozy.SpectralC Nine.Soft

theorem visible_norm (v : Fin 3) (sk : Bool) :
    NormLe (fun i j => full (data v true) sk i j) (cap v true sk : ℝ) := by
  fin_cases v
  · exact norm_of_tables 0 true sk _ _ (MixtureIVisible.gram_checked sk) MixtureIVisible.delta_checked
      (fun s => PSD.sound _ (MixtureIVisible.tests sk s))
  · exact norm_of_tables 1 true sk _ _ (MixtureIIVisible.gram_checked sk) MixtureIIVisible.delta_checked
      (fun s => PSD.sound _ (MixtureIIVisible.tests sk s))
  · exact norm_of_tables 2 true sk _ _ (ELVisible.gram_checked sk) ELVisible.delta_checked
      (fun s => PSD.sound _ (ELVisible.tests sk s))

end Sarkozy.RecordInduction.UpperRepair.DenseMerge
