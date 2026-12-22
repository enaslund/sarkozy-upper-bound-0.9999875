module

public import Supplement.SelectedRestorationPhysicalPrices
public import Supplement.SelectedHistogramComplete

/-! The Section 28 cap on an individual greedy block follows from the
verified histogram of the actual selected primes. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Restoration.Census

open Finset Sarkozy.PartV Sarkozy.PaperNumbers Sarkozy.BlockSpecPaper Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.CancellationSteps

theorem physical_greedy_cap (i : Fin 33) {k : ℕ} (hk : k ∈ partsOf i)
    {B : List ℕ} (hB : B ∈ greedyOf k) :
    Real.log (B.prod:ℝ) ≤ ((data i).logCap:ℝ) :=
  greedy_block_cap HistogramReplay.physical_histogram i hk hB

/-- The assigned exponential cap bounds the physical selection price on the
actual paper block, including blocks truncated by the prime coordinate set. -/
theorem physical_selection_cap (i : Fin 33) {a : ℝ} (ha : 0 ≤ a)
    {U : Fin 310 → CellRule} (b : PaperBlock (paperCellWith U)) (hs : blockSite b = .inl i) :
    paperSelAt (paperAtomMap (paperBlockOf (paperCellWith U))) a (.inr b) ≤ assignedCap a i :=
  selected_block_price HistogramReplay.physical_histogram i ha b hs

/-- The Section 28 assigned gain for the selected pieces is a lower bound
for the Section 22 restoration of this actual word of middle blocks. -/
theorem physical_word_gain {a : ℝ} (ha : 0 ≤ a) {U : Fin 310 → CellRule}
    (S : Finset (PaperBlock (paperCellWith U))) (i : PaperBlock (paperCellWith U) → Fin 33)
    (hs : ∀ b ∈ S, blockSite b = .inl (i b)) {M N χ X : ℝ}
    (hM : 1 ≤ M) (hMN : M ≤ N) (hχ : 0 ≤ χ) (hχX : χ ≤ X) :
    gain (∏ b ∈ S, assignedCap a (i b)) ((∏ b ∈ S, assignedMass (i b))-1) N X ≤
      Variance.restorationF
        (∏ b ∈ S, paperSelAt (paperAtomMap (paperBlockOf (paperCellWith U))) a (.inr b))
        ((∏ b ∈ S, midPoly (MiddleRecords.pieceWeights (i b)) (1/Real.sqrt (blockLeast b)))-1) M χ :=
  selected_word_gain HistogramReplay.physical_histogram ha S i hs hM hMN hχ hχX

end Sarkozy.RecordInduction.Selected.Restoration.Census
