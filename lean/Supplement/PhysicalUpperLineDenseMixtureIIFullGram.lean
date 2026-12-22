module

public import Supplement.PhysicalUpperLineDenseInteger
public import Supplement.PhysicalUpperLineDenseMixtureIIFullData

/-! The stored Gram entries agree with the exact higher-star products
of the physical graph mixture on every pair of sites. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.MixtureIIFull
open Nine.Soft

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem row0 : ∀ (sk : Bool) (j : Fin 18), PSD.entry (leaves sk) 0 j = (integerGram 1 false sk 0 j : ℚ) / (denominator false : ℚ) := by decide +kernel
private theorem row1 : ∀ (sk : Bool) (j : Fin 18), PSD.entry (leaves sk) 1 j = (integerGram 1 false sk 1 j : ℚ) / (denominator false : ℚ) := by decide +kernel
private theorem row2 : ∀ (sk : Bool) (j : Fin 18), PSD.entry (leaves sk) 2 j = (integerGram 1 false sk 2 j : ℚ) / (denominator false : ℚ) := by decide +kernel
private theorem row3 : ∀ (sk : Bool) (j : Fin 18), PSD.entry (leaves sk) 3 j = (integerGram 1 false sk 3 j : ℚ) / (denominator false : ℚ) := by decide +kernel
private theorem row4 : ∀ (sk : Bool) (j : Fin 18), PSD.entry (leaves sk) 4 j = (integerGram 1 false sk 4 j : ℚ) / (denominator false : ℚ) := by decide +kernel
private theorem row5 : ∀ (sk : Bool) (j : Fin 18), PSD.entry (leaves sk) 5 j = (integerGram 1 false sk 5 j : ℚ) / (denominator false : ℚ) := by decide +kernel
private theorem row6 : ∀ (sk : Bool) (j : Fin 18), PSD.entry (leaves sk) 6 j = (integerGram 1 false sk 6 j : ℚ) / (denominator false : ℚ) := by decide +kernel
private theorem row7 : ∀ (sk : Bool) (j : Fin 18), PSD.entry (leaves sk) 7 j = (integerGram 1 false sk 7 j : ℚ) / (denominator false : ℚ) := by decide +kernel
private theorem row8 : ∀ (sk : Bool) (j : Fin 18), PSD.entry (leaves sk) 8 j = (integerGram 1 false sk 8 j : ℚ) / (denominator false : ℚ) := by decide +kernel
private theorem row9 : ∀ (sk : Bool) (j : Fin 18), PSD.entry (leaves sk) 9 j = (integerGram 1 false sk 9 j : ℚ) / (denominator false : ℚ) := by decide +kernel
private theorem row10 : ∀ (sk : Bool) (j : Fin 18), PSD.entry (leaves sk) 10 j = (integerGram 1 false sk 10 j : ℚ) / (denominator false : ℚ) := by decide +kernel
private theorem row11 : ∀ (sk : Bool) (j : Fin 18), PSD.entry (leaves sk) 11 j = (integerGram 1 false sk 11 j : ℚ) / (denominator false : ℚ) := by decide +kernel
private theorem row12 : ∀ (sk : Bool) (j : Fin 18), PSD.entry (leaves sk) 12 j = (integerGram 1 false sk 12 j : ℚ) / (denominator false : ℚ) := by decide +kernel
private theorem row13 : ∀ (sk : Bool) (j : Fin 18), PSD.entry (leaves sk) 13 j = (integerGram 1 false sk 13 j : ℚ) / (denominator false : ℚ) := by decide +kernel
private theorem row14 : ∀ (sk : Bool) (j : Fin 18), PSD.entry (leaves sk) 14 j = (integerGram 1 false sk 14 j : ℚ) / (denominator false : ℚ) := by decide +kernel
private theorem row15 : ∀ (sk : Bool) (j : Fin 18), PSD.entry (leaves sk) 15 j = (integerGram 1 false sk 15 j : ℚ) / (denominator false : ℚ) := by decide +kernel
private theorem row16 : ∀ (sk : Bool) (j : Fin 18), PSD.entry (leaves sk) 16 j = (integerGram 1 false sk 16 j : ℚ) / (denominator false : ℚ) := by decide +kernel
private theorem row17 : ∀ (sk : Bool) (j : Fin 18), PSD.entry (leaves sk) 17 j = (integerGram 1 false sk 17 j : ℚ) / (denominator false : ℚ) := by decide +kernel

theorem gram_checked (sk : Bool) (i j : Fin 18) : PSD.entry (leaves sk) i j = gram (cached 1 false) sk i j := by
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
  · exact row12 sk j
  · exact row13 sk j
  · exact row14 sk j
  · exact row15 sk j
  · exact row16 sk j
  · exact row17 sk j

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.MixtureIIFull
