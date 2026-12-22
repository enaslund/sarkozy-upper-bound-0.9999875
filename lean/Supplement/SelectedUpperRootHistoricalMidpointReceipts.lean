module

public import Supplement.SelectedUpperRootHistoricalSharpNonstar
import all Supplement.SelectedUpperRootHistoricalHighPrefix
import all Supplement.SelectedUpperRootHistoricalHighOperators
import all Supplement.SelectedUpperRootHistoricalInterpolation

/-! Assemble the low and high prices on one and the same checked family.
This allows the last graded low anchor and the next high anchor to be
interpolated at the physical midpoint. -/
@[expose] public section
namespace Sarkozy.HistoricalHigh.Midpoint
open Finset F3Kernel ExtractionK HistoricalFull HistoricalFull.FourColumns HistoricalAssembly HistoricalForest
open Supplement.AnchorPrice UpperCapsPaper

theorem joint {c : Cut} {mid : ℕ} {low : Table} {high : HighTable}
    (gap : Span c (headEnd c) mid (gapMass c) low high) (ordered : mid ≤ startKey)
    (pl : ∀ j i b,low j i b ≤ lowRoom c j i b) (ph : ∀ j i b,high j i b ≤ highRoom c j i b) :
    ∃ cs, ChunksAccepted (constants c) 0 cs ∧ FullCoverage c cs ∧
      TotalsWithin c (chunksOutputs (constants c) 0 cs) ∧ ∀ j,Within c j (chunksOutputs (constants c) 0 cs) := by
  obtain ⟨cs,v,hpref⟩ := prefix_of_gap gap
  have ls := full_of_prefix v ordered (fun j i b => by
    have h := pl j i b
    have hs := (head_within c).1 j i b
    unfold lowRoom at h
    unfold add
    omega)
  refine ⟨cs++(suffix c).chunks,ls.1,ls.2.1,ls.2.2,?_⟩
  intro j i
  rw [outputs_append,v.last]
  have hb (b : Bool) : charge c j i b (chunksOutputs (constants c) 0 cs)+
      charge c j i b (chunksOutputs (constants c) mid (suffix c).chunks) ≤ budget c j i b := by
    rw [hpref,(suffixPrice c).correct mid (ordered.trans (starts_after c))]
    have h := ph j i b
    have hhead := (head_within c).2 j i b
    have hend := suffix_within c j i b
    dsimp only
    unfold highRoom remaining at *
    omega
  constructor
  · simpa only [charge,budget,weightSum,List.map_append,List.sum_append,Bool.false_eq_true,ite_false] using hb false
  · simpa only [charge,budget,weightSum,List.map_append,List.sum_append,ite_true] using hb true

noncomputable def ck (c : Cut) (cs : List CertificateChunk) (k : ℕ) (Q : ℝ) : ℝ :=
  let os := chunksOutputs (constants c) 0 cs
  gpLeafCk c.graph c.sign 36 (decT (constants c).ET) (outputsFamily os) (outputRecordFunction (constants c) os) k Q

theorem high_ck {c : Cut} {cs : List CertificateChunk} (j : Fin 5) (h : ChunksAccepted (constants c) 0 cs)
    (totals : Within c j (chunksOutputs (constants c) 0 cs)) (k : ℕ) (hk : k ∈ ({2,3,4}:Finset ℕ)) :
    ck c cs k (anchor j) ≤ (upper c j k:ℝ) := by
  have hz : k=2 ∨ k=3 ∨ k=4 := by simpa using hk
  let i : Fin 3 := ⟨k-2,by omega⟩
  have hi : i.val+2=k := by dsimp [i]; omega
  have hu := upper_sound c j i
  have hs := checked_parity c j h i totals
  dsimp only at hs
  rw [hi] at hu hs
  apply le_trans _ hu
  rw [graph_price]
  unfold ck gpLeafCk
  rw [sum_gpLeafCoef]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs (sq_nonneg _))
    (pow_nonneg (sub_nonneg.mpr (ehat c j).le) _)

theorem low_ck {c : Cut} {cs : List CertificateChunk} (j : Fin 19) (h : ChunksAccepted (constants c) 0 cs)
    (totals : TotalsWithin c (chunksOutputs (constants c) 0 cs)) (k : ℕ) (hk : k ∈ ({2,3,4}:Finset ℕ)) :
    ck c cs k (LowInterpolation.point j) ≤ (LowInterpolation.cap c j k:ℝ) :=
  LowInterpolation.paid_anchor c h totals j k hk

end Sarkozy.HistoricalHigh.Midpoint
