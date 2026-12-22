module

public import Supplement.SelectedStageData
public import Sarkozy.PaperNumbers.Histogram

/-! Exact-piece charges at the selected anchor. The histogram premise is the
inequality on actual sorted prime lists from the paper partition. The numerical
bucket repricing at the selected anchor is checked here. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Selected.StagePrice

open Finset Sarkozy.PaperNumbers Sarkozy.Certificates Sarkozy.PartV Sarkozy.PartVLaws
  Sarkozy.BlockSpecPaper Sarkozy.MainTarget

/-- Fixed-point scale for selected-anchor exponential prices. -/
def priceScale : ℕ := 10^90
/-- Rounded-up fixed-point price for one log-price bucket. -/
def priceStep : ℕ :=
  1000015475793245038113586386868276856289024897521962122885370827914238505648033095257649987

private def delta : ℚ := 2 * anchor * (2^40*570) / 2^56

private theorem bucket_bound {b : ℕ} (hb : b ≤ 2^16) :
    Real.exp (2 * (anchor:ℝ) * integerBudget * (b:ℝ) / 2^56) ≤
      (powUp priceScale 20 priceStep b : ℝ) / priceScale := by
  let w : ExpWitness := ⟨1,20,0,(priceStep : ℚ)/priceScale⟩
  have hw : w.Valid delta ⟨0,(priceStep : ℚ)/priceScale⟩ := by
    unfold ExpWitness.Valid
    decide +kernel
  have he : Real.exp (delta:ℝ) ≤ (priceStep:ℝ)/priceScale := by
    have h := (ExpWitness.sound hw).2
    change Real.exp (delta:ℝ) ≤ (((priceStep:ℚ)/priceScale : ℚ) : ℝ) at h
    simpa only [Rat.cast_div, Rat.cast_natCast] using h
  have hd : 2 * (anchor:ℝ) * integerBudget * (b:ℝ) / 2^56 = b * (delta:ℝ) := by
    unfold delta integerBudget middleBudget
    push_cast
    ring
  rw [hd, Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le he b).trans
    (powUp_spec (by decide : 0 < priceScale) priceStep 20 b (by omega))

/-- The numerator of the rounded price of a single part. -/
def partPrice (k d : ℕ) : ℕ :=
  ((histN k).map fun e => powUp priceScale 20 priceStep e.1 * wsel d e).sum

/-- Integer upper bound for the histogram price of all exact parts of a piece,
in units of 2⁻⁹⁵ times the reciprocal fixed-point scale. -/
def exactUnits (i : Fin 33) (d : ℕ) : ℕ := ((partsIn i).map fun k => partPrice k d).sum

private theorem histogram_part (hH : HistogramClaim) {k : ℕ} (hk : k < 35) {d : ℕ}
    (hd : d = 2 ∨ d = 3) :
    Misc.exactBound binU (anchor:ℝ) d (partList k) ≤ (partPrice k d : ℝ) / ((priceScale:ℝ)*2^95) := by
  let f (b : ℕ) := Real.exp (2*(anchor:ℝ)*integerBudget*(b:ℝ)/2^56)
  unfold Misc.exactBound
  calc _ ≤ ∑ b ∈ Icc 1 (2^16), f b * ((histAt k d b : ℝ)/2^95) := by
          apply sum_le_sum
          intro b hb
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          apply div_le_div_of_nonneg_right _ (by positivity)
          have h := (Nat.cast_le (α := ℝ)).mpr (hH k hk d hd b hb)
          rw [Nat.cast_list_sum, List.map_map] at h
          exact h
    _ = ((histN k).map fun e => f e.1 * (wsel d e:ℝ)).sum / 2^95 := by
          rw [← sum_regroup _ f (wsel d) (histN k) (histN_buckets k hk), Finset.sum_div]
          exact sum_congr rfl fun b _ => by unfold histAt; ring
    _ ≤ ((histN k).map fun e => (powUp priceScale 20 priceStep e.1:ℝ) / priceScale *
        (wsel d e:ℝ)).sum / 2^95 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply List.sum_le_sum
          intro e he
          exact mul_le_mul_of_nonneg_right (bucket_bound (mem_Icc.mp (histN_buckets k hk e he)).2)
            (Nat.cast_nonneg _)
    _ = _ := by
          unfold partPrice
          rw [Nat.cast_list_sum, List.map_map]
          have hx (e : ℕ × ℕ × ℕ) :
              (powUp priceScale 20 priceStep e.1:ℝ)/priceScale * (wsel d e:ℝ) =
                ((Nat.cast ∘ fun z => powUp priceScale 20 priceStep z.1 * wsel d z) e:ℝ)/priceScale := by
            simp only [Function.comp_apply,Nat.cast_mul]
            ring
          simp only [hx]
          rw [list_sum_div_const,div_div]

/-- All exact parts of each selected piece, including the greedy part of the
piece that crosses the BMOR threshold. -/
theorem exactPart_bound (hH : HistogramClaim) (i : Fin 33) {d : ℕ} (hd : d=2 ∨ d=3) :
    ((paperPiece i).parts.map (Misc.exactBound binU (anchor:ℝ) d)).sum ≤
      (exactUnits i d:ℝ)/((priceScale:ℝ)*2^95) := by
  let f := fun k => Misc.exactBound binU (anchor:ℝ) d (partList k)
  change (((partsOf i).map partList).map (Misc.exactBound binU (anchor:ℝ) d)).sum ≤ _
  rw [List.map_map]
  calc ((partsOf i).map f).sum ≤ ((partsIn i).map f).sum := by
          apply List.Sublist.sum_le_sum ((List.filter_sublist).map _)
          intro t ht
          obtain ⟨k, -,rfl⟩ := List.mem_map.mp ht
          exact exactBound_nonneg _ _ _
    _ ≤ ((partsIn i).map fun k => (partPrice k d : ℝ)/((priceScale:ℝ)*2^95)).sum := by
          apply List.sum_le_sum
          intro k hk
          exact histogram_part hH (List.mem_range.mp (List.mem_filter.mp hk).1) hd
    _ = _ := by
          unfold exactUnits
          rw [list_sum_div_const,Nat.cast_list_sum,List.map_map]
          rfl

/-- The evaluated anchor price of the recorded greedy buckets on a piece. -/
def histogramPrice (i : Fin 33) (d : ℕ) : ℚ :=
  (exactUnits i d : ℚ) / (10^90 * 2^95)

theorem exactPart_le_histogramPrice (hH : HistogramClaim) (i : Fin 33) {d : ℕ} (hd : d=2 ∨ d=3) :
    ((paperPiece i).parts.map (Misc.exactBound binU (anchor:ℝ) d)).sum ≤ (histogramPrice i d:ℝ) := by
  unfold histogramPrice
  push_cast
  have he : (priceScale:ℝ) = 10^90 := by norm_num [priceScale]
  simpa only [he] using exactPart_bound hH i hd

/-- Only geometric cells remain on the last four pieces. -/
theorem histogramPrice_zero {i : Fin 33} (hi : 29 ≤ i.val) (d : ℕ) : histogramPrice i d = 0 := by
  have h : ∀ j : Fin 33, 29 ≤ j.val → partsIn j = [] := by decide +kernel
  simp [histogramPrice,exactUnits,h i hi]

/-- The mixed piece has just one greedy part below the analytic threshold. -/
theorem mixed_histogram_units : exactUnits 28 2 =
    10656222987813198034389881012487535225885776078788604378827627807471964287832615992033648611881195522654086071634660 ∧
    exactUnits 28 3 =
    158163004180682177076879318896345745820435142757590900062024911310726375187237171002273500182362713323869376105 := by decide +kernel

private theorem exact_piece_checks : ∀ i : Fin 33, i.val < 28 →
    exactUnits i 2 * 10^60 ≤ units2 i * (priceScale * 2^95) ∧
    exactUnits i 3 * 10^60 ≤ units3 i * (priceScale * 2^95) := by decide +kernel

/-- The actual selected piece bound on the 28 pieces wholly below the cell
threshold, for the two degrees used in the Gram and first-stage estimates. -/
theorem exactPiece_caps (hH : HistogramClaim) (i : Fin 33) (hi : i.val < 28) :
    pieceBound (anchor:ℝ) 2 i ≤ (cap2 i:ℝ) ∧ pieceBound (anchor:ℝ) 3 i ≤ (cap3 i:ℝ) := by
  have ht := exact_piece_checks i hi
  have hden : 0 < (priceScale:ℝ)*2^95 := by unfold priceScale; positivity
  unfold pieceBound cap2 cap3
  rw [cellBound_low hi,cellBound_low hi,add_zero,add_zero]
  push_cast
  constructor
  · apply (exactPart_bound hH i (Or.inl rfl)).trans
    rw [div_le_div_iff₀ hden (by positivity)]
    exact_mod_cast ht.1
  · apply (exactPart_bound hH i (Or.inr rfl)).trans
    rw [div_le_div_iff₀ hden (by positivity)]
    exact_mod_cast ht.2

end Sarkozy.RecordInduction.Selected.StagePrice
