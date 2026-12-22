module

public import Supplement.HistoricalFull.FirstBound
public import Supplement.HistoricalFull.PhysicalComplement
public import Supplement.HistoricalFull.FourCols20
public import Supplement.HistoricalFull.FourCols22

/-! # Historical LL20 and LL22 nonstars on columns 32–35

All compressed classes beginning in these four columns are replayed and priced
in Lean, using the historical trees and all nineteen anchors. The suffix is
exhaustive on the four-column restriction with the original signed operator
and the full half law. For the unrestricted operators, only an earlier prefix
with the remaining mass and the remaining parity budgets is needed.
-/

@[expose] public section

namespace Sarkozy.HistoricalFull.FourColumns

open Finset Extraction ExtractionK F3Kernel Labellings UpperCapsPaper HistoricalForest
open Supplement.AnchorPrice HistoricalAssembly

noncomputable def suffix : (c : Cut) → Block c
  | .ll20 => FourCols20.block
  | .ll22 => FourCols22.block

def startKey : ℕ := (64*32)*2^25

theorem starts_after (c : Cut) : startKey ≤ (suffix c).first := by cases c <;> decide +kernel

def subsetCount : Cut → ℕ
  | .ll20 => 4398046503925
  | .ll22 => 1099511623666

theorem checked_mass (c : Cut) : (suffix c).mass = subsetCount c := by
  cases c <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem graph_mass (c : Cut) : nonstarMass (restrictedEdges (constants c) 32) = subsetCount c := by
  cases c <;> decide +kernel

theorem card (c : Cut) : (nonstars (restrictedEdges (constants c) 32)).card = subsetCount c :=
  (card_nonstars_eq_mass _).trans (graph_mass c)

theorem family (c : Cut) :
    chunksFamily (constants c) (suffix c).chunks = nonstars (restrictedEdges (constants c) 32) :=
  family_at_columns c (suffix c) 32 (starts_after c) ((checked_mass c).trans (graph_mass c).symm)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem within_book (c : Cut) : ∀ j i odd, (suffix c).prices j i odd ≤ book c j i odd := by
  cases c <;> decide +kernel

open SpectralD in
/-- Bounds for both physical LL20 norms of the complete four-column restriction. -/
theorem LL20_operator (j : Fin 19) {p : ℕ} [Fact p.Prime] (hW : WeilBound (ZMod p))
    (h4 : FourCycleBound p) (hp : ((ll20Row j).1 : ℝ) ≤ p) :
    let hne := Root.LL20_low_nonempty (low_of_historical_anchor j hp) hW
    let μ := Root.LL20.halfLaw hne
    let K := kernel (p := p) LL20 32 GraphData.equiv20 GraphData.sign20
    let B := HistoricalApplied.rowPolynomial GraphData.graph20 (ll20Row j).1 (Real.sqrt p)⁻¹
      (sixPrices (suffix .ll20).prices j)
    ‖LinearMap.toContinuousLinearMap (Spectral.kernelOp μ K)‖ ≤ B ∧
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC μ.weight K)‖ ≤ B := by
  let b := suffix .ll20
  have h := LL20_partial_weights (b.verified 0 (Nat.zero_le _)).accepted j hW h4 hp
  exact (kernel_of_family (p := p) .ll20 b 32 (family .ll20) GraphData.equiv20 GraphData.sign20) ▸
    (polynomial_of_block .ll20 b j (Real.sqrt p)⁻¹) ▸ h

open SpectralD in
/-- Bounds for both physical LL22 norms of the complete four-column restriction. -/
theorem LL22_operator (j : Fin 19) {p : ℕ} [Fact p.Prime] (hW : WeilBound (ZMod p))
    (h4 : FourCycleBound p) (hp : ((ll20Row j).1 : ℝ) ≤ p) :
    let hne := Root.LL22_low_nonempty (low_of_historical_anchor j hp) hW
    let μ := Root.LL22.halfLaw hne
    let K := kernel (p := p) LL22 32 GraphData.equiv22 GraphData.sign22
    let B := HistoricalApplied.rowPolynomial GraphData.graph22 (ll20Row j).1 (Real.sqrt p)⁻¹
      (sixPrices (suffix .ll22).prices j)
    ‖LinearMap.toContinuousLinearMap (Spectral.kernelOp μ K)‖ ≤ B ∧
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC μ.weight K)‖ ≤ B := by
  let b := suffix .ll22
  have h := LL22_partial_weights (b.verified 0 (Nat.zero_le _)).accepted j hW h4 hp
  exact (kernel_of_family (p := p) .ll22 b 32 (family .ll22) GraphData.equiv22 GraphData.sign22) ▸
    (polynomial_of_block .ll22 b j (Real.sqrt p)⁻¹) ▸ h

open SpectralD in
/-- Both unrestricted LL20 norms are bounded by the real norm of the literal
complement plus the certified price of the four terminal columns. -/
theorem LL20_full_vs_complement (j : Fin 19) {p : ℕ} [Fact p.Prime] (hW : WeilBound (ZMod p))
    (h4 : FourCycleBound p) (hp : ((ll20Row j).1 : ℝ) ≤ p) :
    let hne := Root.LL20_low_nonempty (low_of_historical_anchor j hp) hW
    let μ := Root.LL20.halfLaw hne
    let C := ‖LinearMap.toContinuousLinearMap (Spectral.kernelOp μ
      (complementKernel (p := p) LL20 32 GraphData.equiv20 GraphData.sign20))‖
    let P := HistoricalApplied.rowPolynomial GraphData.graph20 (ll20Row j).1 (Real.sqrt p)⁻¹
      (sixPrices (suffix .ll20).prices j)
    ‖LinearMap.toContinuousLinearMap (Cx.nsOp Root.LL20 hne)‖ ≤ C+P ∧
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC μ.weight (Cx.nsKer (p := p) Root.LL20))‖ ≤ C+P := by
  intro hne μ C P
  apply norm_of_real_remainder μ _ _ _ (LL20_kernel_split 32) (tailBound := P)
  · change C ≤ C+P-P
    rw [add_sub_cancel_right]
  · exact (LL20_operator j hW h4 hp).1

open SpectralD in
/-- Both unrestricted LL22 norms are bounded by the real norm of the literal
complement plus the certified price of the four terminal columns. -/
theorem LL22_full_vs_complement (j : Fin 19) {p : ℕ} [Fact p.Prime] (hW : WeilBound (ZMod p))
    (h4 : FourCycleBound p) (hp : ((ll20Row j).1 : ℝ) ≤ p) :
    let hne := Root.LL22_low_nonempty (low_of_historical_anchor j hp) hW
    let μ := Root.LL22.halfLaw hne
    let C := ‖LinearMap.toContinuousLinearMap (Spectral.kernelOp μ
      (complementKernel (p := p) LL22 32 GraphData.equiv22 GraphData.sign22))‖
    let P := HistoricalApplied.rowPolynomial GraphData.graph22 (ll20Row j).1 (Real.sqrt p)⁻¹
      (sixPrices (suffix .ll22).prices j)
    ‖LinearMap.toContinuousLinearMap (Cx.nsOp Root.LL22 hne)‖ ≤ C+P ∧
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC μ.weight (Cx.nsKer (p := p) Root.LL22))‖ ≤ C+P := by
  intro hne μ C P
  apply norm_of_real_remainder μ _ _ _ (LL22_kernel_split 32) (tailBound := P)
  · change C ≤ C+P-P
    rw [add_sub_cancel_right]
  · exact (LL22_operator j hW h4 hp).1

/-- Upward integer ceilings for the quadratic, cubic and quartic coefficients
of the four-column kernel at the first anchor. -/
def firstCaps : Cut → List ℕ
  | .ll20 => [3807425, 3612937545, 1064260066095]
  | .ll22 => [1362437, 536086417, 145872116232]

def firstNumerator : Cut → ℕ | .ll20 => 27056 | .ll22 => 9682

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem checked_first_coefficients (c : Cut) : ∀ t : Fin 3,
    HistoricalSums.priceCheck (deg8Count c) (deg10Count c)
      (firstEntry (sixPrices (suffix c).prices 0) (firstCaps c) (2+t.val)) = true := by
  cases c <;> decide +kernel

theorem physical_first_price (c : Cut) {p : ℕ} (hp : (2:ℝ)^47 ≤ p) :
    HistoricalApplied.rowPolynomial c.graph (ll20Row 0).1 (Real.sqrt p)⁻¹
      (sixPrices (suffix c).prices 0) ≤ (firstNumerator c : ℝ)/10^12 := by
  rw [HistoricalColumns.first_anchor]
  refine (first_row_bound c _ _ hp (checked_first_coefficients c)).trans ?_
  cases c <;> norm_num [firstCaps, firstNumerator]

open SpectralD in
/-- Both four-column LL20 operator norms for primes at or above the first anchor. -/
theorem LL20_first {p : ℕ} [Fact p.Prime] (hW : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hp : (2:ℝ)^47 ≤ p) :
    let hne := Root.LL20_low_nonempty (low_of_historical_anchor 0 (HistoricalColumns.first_anchor ▸ hp)) hW
    let μ := Root.LL20.halfLaw hne
    let K := kernel (p := p) LL20 32 GraphData.equiv20 GraphData.sign20
    ‖LinearMap.toContinuousLinearMap (Spectral.kernelOp μ K)‖ ≤ 27056/(10:ℝ)^12 ∧
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC μ.weight K)‖ ≤ 27056/(10:ℝ)^12 := by
  have h := LL20_operator 0 hW h4 (HistoricalColumns.first_anchor ▸ hp)
  have b := physical_first_price .ll20 hp
  exact ⟨h.1.trans b, h.2.trans b⟩

open SpectralD in
/-- Both four-column LL22 operator norms for primes at or above the first anchor. -/
theorem LL22_first {p : ℕ} [Fact p.Prime] (hW : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hp : (2:ℝ)^47 ≤ p) :
    let hne := Root.LL22_low_nonempty (low_of_historical_anchor 0 (HistoricalColumns.first_anchor ▸ hp)) hW
    let μ := Root.LL22.halfLaw hne
    let K := kernel (p := p) LL22 32 GraphData.equiv22 GraphData.sign22
    ‖LinearMap.toContinuousLinearMap (Spectral.kernelOp μ K)‖ ≤ 9682/(10:ℝ)^12 ∧
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC μ.weight K)‖ ≤ 9682/(10:ℝ)^12 := by
  have h := LL22_operator 0 hW h4 (HistoricalColumns.first_anchor ▸ hp)
  have b := physical_first_price .ll22 hp
  exact ⟨h.1.trans b, h.2.trans b⟩

/-- Unrestricted mass left after all four-column nonstars have been certified. -/
def remainingMass (c : Cut) := nonstarMass (decT (constants c).ET) - subsetCount c


/-- The remaining mass is precisely the number of full-graph nonstars
containing an edge before column 32. -/
theorem complement_card (c : Cut) :
    (nonstars (decT (constants c).ET) \ nonstars (restrictedEdges (constants c) 32)).card =
      remainingMass c := by
  have hs : nonstars (restrictedEdges (constants c) 32) ⊆ nonstars (decT (constants c).ET) := by
    intro S h
    obtain ⟨sub, nonstar⟩ := mem_nonstars.mp h
    exact mem_nonstars.mpr ⟨fun a ha => (mem_filter.mp (sub ha)).1, nonstar⟩
  exact (card_sdiff_of_subset hs).trans (congrArg₂ Nat.sub (card_nonstars_eq_mass _) (card c))

theorem LL20_remainingMass : remainingMass .ll20 = 2^384 - 4398046650926 := by
  simp only [remainingMass, constants, subsetCount, LL20_nonstarMass]
  decide +kernel

theorem LL22_remainingMass : remainingMass .ll22 = 2^360 - 1099511696963 := by
  simp only [remainingMass, constants, subsetCount, LL22_nonstarMass]
  decide +kernel

/-- Supply an ordered prefix for the remaining mass, using only the unused price
in each anchor, size and parity bin. The suffix contributes both its full
physical mass and its already checked price. -/
theorem full_of_prefix {c : Cut} {mid : ℕ} {prior : List CertificateChunk} {prices : Table}
    (v : Verified c 0 mid (remainingMass c) prior prices) (hmid : mid ≤ startKey)
    (hprices : ∀ j i odd, prices j i odd ≤ residual c (suffix c) j i odd) :
    ChunksAccepted (constants c) 0 (prior++(suffix c).chunks) ∧
    FullCoverage c (prior++(suffix c).chunks) ∧
    TotalsWithin c (chunksOutputs (constants c) 0 (prior++(suffix c).chunks)) := by
  apply complete (suffix c) v (hmid.trans (starts_after c)) _ (within_book c) hprices
  rw [remainingMass, checked_mass, ← graph_mass]
  exact Nat.sub_add_cancel (mass_le_of_restriction _ _)

/-- The paper's full nineteen LL20 anchor tables, conditional on the earlier
root classes alone. -/
theorem LL20_tables_of_prefix {mid : ℕ} {prior : List CertificateChunk} {prices : Table}
    (v : Verified .ll20 0 mid (remainingMass .ll20) prior prices) (hmid : mid ≤ startKey)
    (hprices : ∀ j i odd, prices j i odd ≤ residual .ll20 (suffix .ll20) j i odd) :
    NonstarAnchorTables := by
  obtain ⟨h, hc, hs⟩ := full_of_prefix v hmid hprices
  exact LL20_tables_of_integer_replay h hc hs

open SpectralD in
/-- Both norms of the full LL20 nonstar, conditional on the earlier classes alone. -/
theorem LL20_operator_of_prefix {mid : ℕ} {prior : List CertificateChunk} {prices : Table}
    (v : Verified .ll20 0 mid (remainingMass .ll20) prior prices) (hmid : mid ≤ startKey)
    (hprices : ∀ j i odd, prices j i odd ≤ residual .ll20 (suffix .ll20) j i odd)
    (j : Fin 19) {p : ℕ} [Fact p.Prime] (hW : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hp : ((ll20Row j).1 : ℝ) ≤ p) :
    let hne := Root.LL20_low_nonempty (low_of_historical_anchor j hp) hW
    let r := (Real.sqrt (p : ℝ))⁻¹
    let row := ll20Row j
    let B := (row.2.1 : ℝ) * r^2 + (row.2.2.1 : ℝ) * r^3 + (row.2.2.2 : ℝ) * r^4
    ‖LinearMap.toContinuousLinearMap (Cx.nsOp Root.LL20 hne)‖ ≤ B ∧
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC (Root.LL20.halfLaw hne).weight
      (Cx.nsKer (p := p) Root.LL20))‖ ≤ B := by
  obtain ⟨h, hc, hs⟩ := full_of_prefix v hmid hprices
  exact LL20_full_weights h hc hs j hW h4 hp

open SpectralD in
/-- Both norms of the full LL22 nonstar, conditional on the earlier classes alone. -/
theorem LL22_operator_of_prefix {mid : ℕ} {prior : List CertificateChunk} {prices : Table}
    (v : Verified .ll22 0 mid (remainingMass .ll22) prior prices) (hmid : mid ≤ startKey)
    (hprices : ∀ j i odd, prices j i odd ≤ residual .ll22 (suffix .ll22) j i odd)
    (j : Fin 19) {p : ℕ} [Fact p.Prime] (hW : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hp : ((ll20Row j).1 : ℝ) ≤ p) :
    let hne := Root.LL22_low_nonempty (low_of_historical_anchor j hp) hW
    let B := historicalPolynomial22 j (Real.sqrt p)⁻¹
    ‖LinearMap.toContinuousLinearMap (Cx.nsOp Root.LL22 hne)‖ ≤ B ∧
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC (Root.LL22.halfLaw hne).weight
      (Cx.nsKer (p := p) Root.LL22))‖ ≤ B := by
  obtain ⟨h, hc, hs⟩ := full_of_prefix v hmid hprices
  exact LL22_full_weights h hc hs j hW h4 hp

end Sarkozy.HistoricalFull.FourColumns
