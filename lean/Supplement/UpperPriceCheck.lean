module

public import Supplement.UpperPriceLedger
public import Supplement.UpperPriceRows

/-! Exact rational reconstruction of the two final upper comparison prices.
The finite witnesses are the five outward block-charge bounds in each band.
The kernel verifies normalization, both ledger polynomials and their totals. -/

@[expose] public section

open Finset

namespace Sarkozy.RecordInduction.UpperPrice

open Sarkozy.PartV Sarkozy.UpperComparison

def row (i : Fin 310) : BandRow := rows[i.val]!
def radiusQ (i : Fin 310) : ℚ := ((row i).radius : ℚ) / 10^25
def inverseQ (i : Fin 310) : ℚ := ((row i).inverse : ℚ) / 10^30
def chargeQ (i : Fin 310) (d : ℕ) : ℚ := ((row i).charges[d-3]?.getD 0 : ℕ) / (10^65 : ℚ)
def scaleQ (i : Fin 310) : ℚ := UpperScale.factor i * inverseQ i
def symCap (i : Fin 310) : ℚ := ((row i).sym : ℚ) / 10^20
def skewCap (i : Fin 310) : ℚ := ((row i).skew : ℚ) / 10^20

def massQ (i : Fin 310) (r : ℚ) : ℚ :=
  ∑ t : PType × PType, ((t.1.mult * t.2.mult : ℕ) : ℚ) *
    ((UpperScale.base i).w t.1 t.2 * r ^ (t.1.deg + t.2.deg) +
      (UpperScale.base i).v t.1 t.2 * r ^ (t.1.deg + t.2.deg + 1))

def totalQ (c : Fin 310 → ℕ → ℚ) (i : Fin 310) : ℚ :=
  scaleQ i * ∑ d ∈ Icc 3 7, c i d * chargeQ i d

def RowOK (i : Fin 310) : Prop :=
  (row i).radius ^ 2 * (UpperScale.base i).stop ≤ 10^50 ∧
  0 ≤ UpperScale.factor i ∧
  1 ≤ inverseQ i * (1 + UpperScale.factor i * (massQ i (radiusQ i) - 1)) ∧
  (∀ d ∈ Icc 3 7, 0 ≤ symQ i d ∧ 0 ≤ skewQ i d) ∧
  totalQ symQ i ≤ symCap i ∧ totalQ skewQ i ≤ skewCap i

instance (i : Fin 310) : Decidable (RowOK i) := by unfold RowOK; infer_instance

set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

private theorem rows_0 : ∀ k : Fin 310, 0 ≤ k.val → k.val < 10 → RowOK k := by
  decide +kernel

private theorem rows_10 : ∀ k : Fin 310, 10 ≤ k.val → k.val < 20 → RowOK k := by
  decide +kernel

private theorem rows_20 : ∀ k : Fin 310, 20 ≤ k.val → k.val < 30 → RowOK k := by
  decide +kernel

private theorem rows_30 : ∀ k : Fin 310, 30 ≤ k.val → k.val < 40 → RowOK k := by
  decide +kernel

private theorem rows_40 : ∀ k : Fin 310, 40 ≤ k.val → k.val < 50 → RowOK k := by
  decide +kernel

private theorem rows_50 : ∀ k : Fin 310, 50 ≤ k.val → k.val < 60 → RowOK k := by
  decide +kernel

private theorem rows_60 : ∀ k : Fin 310, 60 ≤ k.val → k.val < 70 → RowOK k := by
  decide +kernel

private theorem rows_70 : ∀ k : Fin 310, 70 ≤ k.val → k.val < 80 → RowOK k := by
  decide +kernel

private theorem rows_80 : ∀ k : Fin 310, 80 ≤ k.val → k.val < 90 → RowOK k := by
  decide +kernel

private theorem rows_90 : ∀ k : Fin 310, 90 ≤ k.val → k.val < 100 → RowOK k := by
  decide +kernel

private theorem rows_100 : ∀ k : Fin 310, 100 ≤ k.val → k.val < 110 → RowOK k := by
  decide +kernel

private theorem rows_110 : ∀ k : Fin 310, 110 ≤ k.val → k.val < 120 → RowOK k := by
  decide +kernel

private theorem rows_120 : ∀ k : Fin 310, 120 ≤ k.val → k.val < 130 → RowOK k := by
  decide +kernel

private theorem rows_130 : ∀ k : Fin 310, 130 ≤ k.val → k.val < 140 → RowOK k := by
  decide +kernel

private theorem rows_140 : ∀ k : Fin 310, 140 ≤ k.val → k.val < 150 → RowOK k := by
  decide +kernel

private theorem rows_150 : ∀ k : Fin 310, 150 ≤ k.val → k.val < 160 → RowOK k := by
  decide +kernel

private theorem rows_160 : ∀ k : Fin 310, 160 ≤ k.val → k.val < 170 → RowOK k := by
  decide +kernel

private theorem rows_170 : ∀ k : Fin 310, 170 ≤ k.val → k.val < 180 → RowOK k := by
  decide +kernel

private theorem rows_180 : ∀ k : Fin 310, 180 ≤ k.val → k.val < 190 → RowOK k := by
  decide +kernel

private theorem rows_190 : ∀ k : Fin 310, 190 ≤ k.val → k.val < 200 → RowOK k := by
  decide +kernel

private theorem rows_200 : ∀ k : Fin 310, 200 ≤ k.val → k.val < 210 → RowOK k := by
  decide +kernel

private theorem rows_210 : ∀ k : Fin 310, 210 ≤ k.val → k.val < 220 → RowOK k := by
  decide +kernel

private theorem rows_220 : ∀ k : Fin 310, 220 ≤ k.val → k.val < 230 → RowOK k := by
  decide +kernel

private theorem rows_230 : ∀ k : Fin 310, 230 ≤ k.val → k.val < 240 → RowOK k := by
  decide +kernel

private theorem rows_240 : ∀ k : Fin 310, 240 ≤ k.val → k.val < 250 → RowOK k := by
  decide +kernel

private theorem rows_250 : ∀ k : Fin 310, 250 ≤ k.val → k.val < 260 → RowOK k := by
  decide +kernel

private theorem rows_260 : ∀ k : Fin 310, 260 ≤ k.val → k.val < 270 → RowOK k := by
  decide +kernel

private theorem rows_270 : ∀ k : Fin 310, 270 ≤ k.val → k.val < 280 → RowOK k := by
  decide +kernel

private theorem rows_280 : ∀ k : Fin 310, 280 ≤ k.val → k.val < 290 → RowOK k := by
  decide +kernel

private theorem rows_290 : ∀ k : Fin 310, 290 ≤ k.val → k.val < 300 → RowOK k := by
  decide +kernel

private theorem rows_300 : ∀ k : Fin 310, 300 ≤ k.val → k.val < 310 → RowOK k := by
  decide +kernel

theorem checked (i : Fin 310) : RowOK i := by
  by_cases h0 : i.val < 10
  · exact rows_0 i (by omega) h0
  by_cases h10 : i.val < 20
  · exact rows_10 i (by omega) h10
  by_cases h20 : i.val < 30
  · exact rows_20 i (by omega) h20
  by_cases h30 : i.val < 40
  · exact rows_30 i (by omega) h30
  by_cases h40 : i.val < 50
  · exact rows_40 i (by omega) h40
  by_cases h50 : i.val < 60
  · exact rows_50 i (by omega) h50
  by_cases h60 : i.val < 70
  · exact rows_60 i (by omega) h60
  by_cases h70 : i.val < 80
  · exact rows_70 i (by omega) h70
  by_cases h80 : i.val < 90
  · exact rows_80 i (by omega) h80
  by_cases h90 : i.val < 100
  · exact rows_90 i (by omega) h90
  by_cases h100 : i.val < 110
  · exact rows_100 i (by omega) h100
  by_cases h110 : i.val < 120
  · exact rows_110 i (by omega) h110
  by_cases h120 : i.val < 130
  · exact rows_120 i (by omega) h120
  by_cases h130 : i.val < 140
  · exact rows_130 i (by omega) h130
  by_cases h140 : i.val < 150
  · exact rows_140 i (by omega) h140
  by_cases h150 : i.val < 160
  · exact rows_150 i (by omega) h150
  by_cases h160 : i.val < 170
  · exact rows_160 i (by omega) h160
  by_cases h170 : i.val < 180
  · exact rows_170 i (by omega) h170
  by_cases h180 : i.val < 190
  · exact rows_180 i (by omega) h180
  by_cases h190 : i.val < 200
  · exact rows_190 i (by omega) h190
  by_cases h200 : i.val < 210
  · exact rows_200 i (by omega) h200
  by_cases h210 : i.val < 220
  · exact rows_210 i (by omega) h210
  by_cases h220 : i.val < 230
  · exact rows_220 i (by omega) h220
  by_cases h230 : i.val < 240
  · exact rows_230 i (by omega) h230
  by_cases h240 : i.val < 250
  · exact rows_240 i (by omega) h240
  by_cases h250 : i.val < 260
  · exact rows_250 i (by omega) h250
  by_cases h260 : i.val < 270
  · exact rows_260 i (by omega) h260
  by_cases h270 : i.val < 280
  · exact rows_270 i (by omega) h270
  by_cases h280 : i.val < 290
  · exact rows_280 i (by omega) h280
  by_cases h290 : i.val < 300
  · exact rows_290 i (by omega) h290
  exact rows_300 i (by omega) i.isLt

theorem witness_shape : rows.size = 310 ∧ ∀ i : Fin 310, (row i).charges.size = 5 := by decide +kernel
theorem caps_sum_exact :
    (∑ i, symCap i) = (0.00871862588555331285 : ℚ) ∧
    (∑ i, skewCap i) = (0.00286838757506670871 : ℚ) := by decide +kernel

theorem caps_sum :
    (∑ i, symCap i) < (0.008718625886 : ℚ) ∧
    (∑ i, skewCap i) < (0.002868387576 : ℚ) := by
  rw [caps_sum_exact.1, caps_sum_exact.2]
  norm_num

end Sarkozy.RecordInduction.UpperPrice
