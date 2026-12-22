module

public import Supplement.MiddleRootTensor
public import Supplement.MiddleRootGates
public import Supplement.MiddleFoldCorrelation
public import Supplement.MiddleFoldMarginals
public import Supplement.MiddleTwoFoldDensities
public import Supplement.UpperBandPrimeInputs

/-! Prime cut estimates imply all three middle root bounds for the selected
partition. Each coefficient comes from the same piece and cut as its budget
and cap. -/

@[expose] public section

namespace Sarkozy.RecordInduction.MiddleRoot

open Finset Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.FiveType Sarkozy.Cuts
  Sarkozy.BlockAdapter Sarkozy.BlockInputs Sarkozy.BlockSpecPaper Sarkozy.MiddleRecords
  Sarkozy.RecordInduction.Selected Sarkozy.FirstStagePaper

/-- The two-layer chamber and layer forms use the actual weight of the
selected root. The one-layer chamber has the uniform record-graph law. -/
def AtPrime (i : Fin 33) (c : Cut) (p : ℕ) [Fact p.Prime] : Prop :=
  let a := params i c
  match c with
  | .one => RootCutCap (Fin 1) a.g a.B p
  | .chamber => PrimeCap (recordData (Fin 2)) (root i) a.g a.B p
  | .layer => PrimeCap recordLayer (root i) a.g a.B p

def PrimeEstimates : Prop :=
  ∀ (i : Fin 33) (p : ℕ) [Fact p.Prime], p % 4 = 3 → pieceStart i ≤ p →
    p < pieceStop i → ∀ c : Cut, AtPrime i c p

theorem rootBounds (h : PrimeEstimates) (b : Blk) (i : Fin 33) (hs : blockSite b = .inl i)
    (hne : MiddleNonempty (primes b)) : RootBounds b i hne (root i) := by
  let least := blockLeast b
  have hX : (1 : ℝ) < pieceStart i := lt_trans (by norm_num) (pieceStart_gt_36 i)
  have hXp (j) : (pieceStart i : ℝ) ≤ (primes b j : ℝ) := by
    exact_mod_cast (blockPrimes_mem_piece hs j).1
  have hbp (j) : (least : ℝ) ≤ (primes b j : ℝ) := by exact_mod_cast blockLeast_le b j
  have hXb : (pieceStart i : ℝ) ≤ (least : ℝ) := by
    obtain ⟨j,hj⟩ := blockLeast_mem b
    change (pieceStart i : ℝ) ≤ (blockLeast b : ℝ)
    rw [← hj]
    exact hXp j
  have hL : ∑ j, Real.log (primes b j) ≤ 570 :=
    middleBudget_real ▸ (PaperNumbers.paperCell_budget b).1 i hs
  have hgp (c : Cut) (j) : ((params i c).g : ℝ) * (√(primes b j : ℝ))⁻¹ < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (inv_anti₀ (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt (hXp j))) (inflation i c).1)
      (inflation i c).2.2.1
  have hp (j) := h i (primes b j) (blockPrimes_mod_ge b j).1
    (blockPrimes_mem_piece hs j).1 (blockPrimes_mem_piece hs j).2
  have hr : 0 ≤ (√(least : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have scale : BlockSpecPaper.blockScale b = (√(least : ℝ))⁻¹ := rpow_neg_half_eq _
  constructor
  · rw [scale]
    apply rootEnvelope_mono _ hr ((inflation i .chamber).2.2.2)
    exact chamber_block (primes b) hne (root i) (inflation i .chamber).1
      (inflation i .chamber).2.1 hX hXb hbp hL (hgp .chamber) (fun j => hp j .chamber)
  · rw [scale]
    apply rootEnvelope_mono _ hr ((inflation i .one).2.2.2)
    exact rootEnvelope₁_of_cutCaps (primes b) hne (inflation i .one).1 (inflation i .one).2.1
      hX hXb hbp hL (hgp .one) (fun j v => (hp j .one (hne.L1 j) v).1)
      (fun j v => (hp j .one (hne.L1 j) v).2)
  · dsimp only
    rw [scale]
    let F := middleBlockFieldLaws (primes b) hne ((root i).law (primes b) hne)
    apply Reserved.below_mono_coeff reservedCut (middleDiag_reserved_positive F .L ())
      (mul_le_mul_of_nonneg_right (inflation i .layer).2.2.2 hr)
    exact layer_block (primes b) hne (root i) (inflation i .layer).1
      (inflation i .layer).2.1 hX hXb hbp hL (hgp .layer) (fun j => hp j .layer)

end Sarkozy.RecordInduction.MiddleRoot

namespace Sarkozy.RecordInduction.MiddleRow

open Sarkozy.Labellings Sarkozy.PartV Sarkozy.FiveType Sarkozy.BlockRows Sarkozy.Peyre

/-- The remaining middle row estimate is the folded two-layer correlation.
The matching correlations and both sets of marginal-density inequalities
hold on the actual conditional laws. -/
def TwoLayerFoldCorrelations (i : Fin 33) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p % 4 = 3 → pieceStart i ≤ p → p < pieceStop i →
    ∀ (hE : (injLabellings (ZMod p) (matchGraph (Fin 2))).Nonempty)
      (hF : (injLabellings (ZMod p) (foldGraph (Fin 2))).Nonempty) b,
      (nuOf (primeLaw p (matchGraph (Fin 2)) hE)).weight b ≠ 0 →
      maxCorr (BlockRows.condLaw (primeLaw p (foldGraph (Fin 2)) hF) b) Prod.fst Prod.snd ≤
        (foldCoeff i .two : ℝ) * (√(p : ℝ))⁻¹

theorem TwoLayerFoldCorrelations.toFoldPrimeRows {i : Fin 33} (h : TwoLayerFoldCorrelations i) :
    FoldPrimeRows i := by
  intro p _ h3 hp hp'
  have h36 : 36 < pieceStart i := by exact_mod_cast BlockAdapter.pieceStart_gt_36 i
  have h19 : 19 ≤ p := by omega
  have h4 : 3 < p := by omega
  refine ⟨fun hE hF => FoldTwo.twoFold_of_corr i h19 h3 hE hF (h p h3 hp hp' hE hF),
    fun hE hF => ⟨?_, FoldOne.densities h4 hE hF⟩⟩
  intro b hb
  have hbF := (primeMid_one p hE hF b).trans_ne hb
  apply (restricted_fold_correlation h4 b _ (FoldOne.jointMass_pos hF b hbF)
    (FoldOne.conditional_weight hF b hbF)
    (fun x _ => (FoldOne.row_degree h4 b x).1) (fun y _ => (FoldOne.col_degree h4 b y).1)).trans
  exact restricted_fold_price i hp

end Sarkozy.RecordInduction.MiddleRow

namespace Sarkozy.RecordInduction.Selected

open Sarkozy.PartV Sarkozy.BlockRows Sarkozy.BlockSpecPaper

/-- Local inputs after deriving all middle root and upper-band block caps
from prime estimates on the selected laws. -/
structure SelectedPrimeInputs : Prop where
  middleTwoLayerFold : ∀ i, MiddleRow.TwoLayerFoldCorrelations i
  middleFoldPrime : ∀ i, VerifiedFold.PrimeEstimate i
  middleRootPrime : MiddleRoot.PrimeEstimates
  upperBands : UpperPrime.BandPrimeInputs

theorem SelectedPrimeInputs.toPrimeLocalInputs (h : SelectedPrimeInputs) : PrimeLocalInputs :=
  ⟨fun i => MiddleRow.primeRows_to_middle (h.middleTwoLayerFold i).toFoldPrimeRows.toRemainingPrimeRows.toPrimeRows, h.middleFoldPrime,
   MiddleRoot.rootBounds h.middleRootPrime, h.upperBands⟩

end Sarkozy.RecordInduction.Selected
