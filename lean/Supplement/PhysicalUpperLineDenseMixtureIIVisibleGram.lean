module

public import Supplement.PhysicalUpperLineDenseInteger
public import Supplement.PhysicalUpperLineDenseMixtureIIVisibleData

/-! The stored Gram entries agree with the exact higher-star products
of the physical graph mixture on every pair of sites. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.MixtureIIVisible
open Nine.Soft

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem row0 : ∀ (sk : Bool) (j : Fin 12), PSD.entry (leaves sk) 0 j = (integerGram 1 true sk 0 j : ℚ) / (denominator true : ℚ) := by decide +kernel
private theorem row1 : ∀ (sk : Bool) (j : Fin 12), PSD.entry (leaves sk) 1 j = (integerGram 1 true sk 1 j : ℚ) / (denominator true : ℚ) := by decide +kernel
private theorem row2 : ∀ (sk : Bool) (j : Fin 12), PSD.entry (leaves sk) 2 j = (integerGram 1 true sk 2 j : ℚ) / (denominator true : ℚ) := by decide +kernel
private theorem row3 : ∀ (sk : Bool) (j : Fin 12), PSD.entry (leaves sk) 3 j = (integerGram 1 true sk 3 j : ℚ) / (denominator true : ℚ) := by decide +kernel
private theorem row4 : ∀ (sk : Bool) (j : Fin 12), PSD.entry (leaves sk) 4 j = (integerGram 1 true sk 4 j : ℚ) / (denominator true : ℚ) := by decide +kernel
private theorem row5 : ∀ (sk : Bool) (j : Fin 12), PSD.entry (leaves sk) 5 j = (integerGram 1 true sk 5 j : ℚ) / (denominator true : ℚ) := by decide +kernel
private theorem row6 : ∀ (sk : Bool) (j : Fin 12), PSD.entry (leaves sk) 6 j = (integerGram 1 true sk 6 j : ℚ) / (denominator true : ℚ) := by decide +kernel
private theorem row7 : ∀ (sk : Bool) (j : Fin 12), PSD.entry (leaves sk) 7 j = (integerGram 1 true sk 7 j : ℚ) / (denominator true : ℚ) := by decide +kernel
private theorem row8 : ∀ (sk : Bool) (j : Fin 12), PSD.entry (leaves sk) 8 j = (integerGram 1 true sk 8 j : ℚ) / (denominator true : ℚ) := by decide +kernel
private theorem row9 : ∀ (sk : Bool) (j : Fin 12), PSD.entry (leaves sk) 9 j = (integerGram 1 true sk 9 j : ℚ) / (denominator true : ℚ) := by decide +kernel
private theorem row10 : ∀ (sk : Bool) (j : Fin 12), PSD.entry (leaves sk) 10 j = (integerGram 1 true sk 10 j : ℚ) / (denominator true : ℚ) := by decide +kernel
private theorem row11 : ∀ (sk : Bool) (j : Fin 12), PSD.entry (leaves sk) 11 j = (integerGram 1 true sk 11 j : ℚ) / (denominator true : ℚ) := by decide +kernel

theorem gram_checked (sk : Bool) (i j : Fin 12) : PSD.entry (leaves sk) i j = gram (cached 1 true) sk i j := by
  rw [gram_integer]
  fin_cases i
  · exact row0 sk j
  · exact row1 sk j
  · exact row2 sk j
  · exact row3 sk j
  · exact row4 sk j
  · exact row5 sk j
  · exact row6 sk j
  · exact row7 sk j
  · exact row8 sk j
  · exact row9 sk j
  · exact row10 sk j
  · exact row11 sk j

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.MixtureIIVisible
