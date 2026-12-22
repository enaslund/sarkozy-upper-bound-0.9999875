module

public import Supplement.SelectedUpperRootHistoricalTokenTest

/-! Exact integer targets for replaying the original archive. On each of the
288 cells, the checked prefix, the middle target and the four terminal
columns add to the published integer, with no loss to natural subtraction. -/
@[expose] public section
namespace Sarkozy.HistoricalHigh

open HistoricalAssembly HistoricalFull HistoricalFull.FourColumns Supplement.AnchorPrice
open RecordInduction.UpperPrime.RootFrame.HistoricalGrid

theorem low_price_split (c : Cut) (j : Fin 19) (i : Fin 3) (b : Bool) :
    headLow c j i b + lowRoom c j i b + (suffix c).prices j i b = book c j i b := by
  have h₁ := within_book c j i b
  have h₂ := (head_within c).1 j i b
  unfold lowRoom HistoricalFull.residual at *
  omega

theorem high_price_split (c : Cut) (j : Fin 5) (i : Fin 3) (b : Bool) :
    headHigh c j i b + highRoom c j i b + (suffixPrice c).amount j i b = budget c j i b := by
  have h₁ := suffix_within c j i b
  have h₂ := (head_within c).2 j i b
  unfold highRoom remaining at *
  omega

/-- Both regenerated middle intervals have this same exclusive end key.
Their starting keys, mask masses and all 144 integer targets depend on the cut. -/
def OriginalSpan (c : Cut) : Prop :=
  Span c (headEnd c) 67705372674 (gapMass c) (lowRoom c) (highRoom c)

/-- Giving the concrete archive at its exact book targets suffices for
the finite token condition in the published exponent. -/
theorem accepts_original (c : RecordInduction.UpperPrime.RootFrame.Cut) (h : OriginalSpan (histCut c)) :
    ∃ blocks, acceptsGap (histCut c) blocks=true := by
  apply (paid_iff_tokens c).mp
  exact ⟨_,_,_,h,by decide +kernel,fun _ _ _ => le_rfl,fun _ _ _ => le_rfl⟩

end Sarkozy.HistoricalHigh
