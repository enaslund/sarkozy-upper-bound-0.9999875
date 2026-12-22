module

public import Supplement.SelectedUpperRootHistoricalBandData
import all Supplement.SelectedUpperRootHistoricalBandData

/-! Both physical nonstar norms at each of the 301 lower starts, using the
two finite historical receipts and the rational coefficient certificates. -/
@[expose] public section
namespace Sarkozy.HistoricalHigh.LowInterpolation.Band

open Finset Extraction ExtractionK Labellings UpperCapsPaper SpectralD Supplement.AnchorPrice HistoricalForest

def poly {K : Type*} [Semiring K] (c : Cut) (b : Fin 301) (r : K) : K :=
  (coeff c b 0:K)*r^2+(coeff c b 1:K)*r^3+(coeff c b 2:K)*r^4

theorem envelope_le (c : Cut) (b : Fin 301) {r : ℝ} (hr : 0≤r) :
    envelope c (left b) (right b) (start b) r ≤ poly c b r := by
  have h2 : price c (left b) (right b) (start b) 2 ≤ coeff c b 0 := price_at c b 0
  have h3 : price c (left b) (right b) (start b) 3 ≤ coeff c b 1 := price_at c b 1
  have h4 : price c (left b) (right b) (start b) 4 ≤ coeff c b 2 := price_at c b 2
  unfold envelope poly
  norm_num only [sum_insert,show (2:ℕ) ∉ ({3,4}:Finset ℕ) by decide,show (3:ℕ) ∉ ({4}:Finset ℕ) by decide,sum_singleton]
  linarith only [mul_le_mul_of_nonneg_right h2 (pow_nonneg hr 2),
    mul_le_mul_of_nonneg_right h3 (pow_nonneg hr 3),mul_le_mul_of_nonneg_right h4 (pow_nonneg hr 4)]

theorem norm_of_gap {c : Cut} {mid : ℕ} {low : HistoricalAssembly.Table} {high : HighTable}
    (span : Span c (headEnd c) mid (gapMass c) low high) (ordered : mid ≤ HistoricalFull.FourColumns.startKey)
    (paid : ∀ j i b,low j i b ≤ lowRoom c j i b) (b : Fin 301)
    {p : ℕ} [Fact p.Prime] (hw : WeilBound (ZMod p)) (hf : FourCycleBound p) (hp : start b ≤ p)
    (hne : (injLabellings (ZMod p) (physical c).G).Nonempty) :
    let D := physical c
    let B := poly c b (Real.sqrt p)⁻¹
    ‖LinearMap.toContinuousLinearMap (Cx.nsOp D hne)‖ ≤ B ∧
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC (D.halfLaw hne).weight (Cx.nsKer (p:=p) D))‖ ≤ B := by
  obtain ⟨hxy,hx,hy,_⟩ := band_located b
  have hab : point (left b) < point (right b) := by rw [point_eq,point_eq]; exact_mod_cast hxy
  have hlo : point (left b) ≤ start b := by rw [point_eq]; exact_mod_cast hx
  have hhi : (start b:ℝ) ≤ point (right b) := by rw [point_eq]; exact_mod_cast hy
  have h := of_gap span ordered paid (left b) (right b) hab hlo hhi hw hf (by exact_mod_cast hp) hne
  have he := envelope_le c b (show 0≤(Real.sqrt p)⁻¹ by positivity)
  exact ⟨h.1.trans he,h.2.trans he⟩

end Sarkozy.HistoricalHigh.LowInterpolation.Band
