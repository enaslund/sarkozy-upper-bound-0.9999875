module

public import Supplement.HistoricalWeights
public import Supplement.RootEnumeration

/-! # Full historical operator estimates from finite replay evidence

The forest is exhaustive when it contains the already verified canonical root headers,
or when its checked total mass equals the number of nonstars. In either case the only
remaining pricing tests are integer comparisons at the historical anchors.
-/

@[expose] public section

namespace Sarkozy.HistoricalForest

open Finset Extraction ExtractionK F3Kernel Labellings UpperCapsPaper HistoricalRoots
open Supplement.AnchorPrice

noncomputable def referenceChunks : Cut → List CertificateChunk
  | .ll20 => CertificateData.LL20.chunks | .ll22 => CertificateData.LL22.chunks

/-- Two finite ways to verify exhaustiveness of the historical root list. -/
def FullCoverage (c : Cut) (cs : List CertificateChunk) : Prop :=
  (∀ k ∈ chunksKeys (referenceChunks c), k ∈ chunksKeys cs) ∨ chunksMass cs = nonstarMass (decT (constants c).ET)

theorem family_of_coverage (c : Cut) {cs : List CertificateChunk} {last : ℕ}
    (h : ChunksAccepted (constants c) last cs) (hfull : FullCoverage c cs) :
    chunksFamily (constants c) cs = nonstars (decT (constants c).ET) := by
  rcases hfull with hk | hm
  · cases c
    · exact replacement_family LL20_wellFormedT LL20_roots_eq_compressed hk
    · exact replacement_family LL22_wellFormedT LL22_roots_eq_compressed hk
  · cases c
    · exact family_eq_nonstars LL20_matrixWordM LL20_wellFormedT LL20_coherent h hm
    · exact family_eq_nonstars LL22_matrixWordM LL22_wellFormedT LL22_coherent h hm

theorem LL20_tables_of_integer_replay {cs : List CertificateChunk} {last : ℕ}
    (h : ChunksAccepted LL20 last cs) (hc : FullCoverage .ll20 cs)
    (hs : TotalsWithin .ll20 (chunksOutputs LL20 last cs)) : NonstarAnchorTables :=
  LL20_nonstarAnchorTables h (family_of_coverage .ll20 h hc) (priceReplay .ll20 h hs)

open SpectralD in
/-- The full historical LL20 operator at every anchor from replay, root coverage and integer sums. -/
theorem LL20_full_weights {cs : List CertificateChunk} {last : ℕ}
    (h : ChunksAccepted LL20 last cs) (hc : FullCoverage .ll20 cs)
    (hs : TotalsWithin .ll20 (chunksOutputs LL20 last cs))
    (j : Fin 19) {p : ℕ} [Fact p.Prime] (hW : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hp : ((ll20Row j).1 : ℝ) ≤ p) :
    let hne := Root.LL20_low_nonempty (low_of_historical_anchor j hp) hW
    let r := (Real.sqrt (p : ℝ))⁻¹
    let row := ll20Row j
    let B := (row.2.1 : ℝ) * r^2 + (row.2.2.1 : ℝ) * r^3 + (row.2.2.2 : ℝ) * r^4
    ‖LinearMap.toContinuousLinearMap (Cx.nsOp Root.LL20 hne)‖ ≤ B ∧
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC (Root.LL20.halfLaw hne).weight
      (Cx.nsKer (p := p) Root.LL20))‖ ≤ B :=
  LL20_operator_bounds h (family_of_coverage .ll20 h hc) (priceReplay .ll20 h hs) j hW h4 hp

open SpectralD in
/-- The full historical LL22 operator at every anchor from replay, root coverage and integer sums. -/
theorem LL22_full_weights {cs : List CertificateChunk} {last : ℕ}
    (h : ChunksAccepted LL22 last cs) (hc : FullCoverage .ll22 cs)
    (hs : TotalsWithin .ll22 (chunksOutputs LL22 last cs))
    (j : Fin 19) {p : ℕ} [Fact p.Prime] (hW : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hp : ((ll20Row j).1 : ℝ) ≤ p) :
    let hne := Root.LL22_low_nonempty (low_of_historical_anchor j hp) hW
    let B := historicalPolynomial22 j (Real.sqrt p)⁻¹
    ‖LinearMap.toContinuousLinearMap (Cx.nsOp Root.LL22 hne)‖ ≤ B ∧
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC (Root.LL22.halfLaw hne).weight
      (Cx.nsKer (p := p) Root.LL22))‖ ≤ B :=
  LL22_operator_bounds h (family_of_coverage .ll22 h hc) (priceReplay .ll22 h hs) j hW h4 hp

open SpectralD SpectralD.Root Spectral InfluenceGlue SecondOrder StarPivot
open scoped InnerProductSpace

/-- The corrected ceiling in the first LL20 row after supplying the nonstar part by
exact integer replay. The separate collision and star-gap inputs are explicit. -/
theorem LL20_first_cap_of_integer_replay {cs : List CertificateChunk} {last : ℕ}
    (h : ChunksAccepted F3Kernel.LL20 last cs) (hc : FullCoverage .ll20 cs)
    (hs : TotalsWithin .ll20 (chunksOutputs F3Kernel.LL20 last cs))
    {p : ℕ} [Fact p.Prime] (hp : firstBand ≤ p) (hp3 : p % 4 = 3)
    (hW : Target.Weil) (hMR : Target.MovingRoot) (h4 : FourCycleBound p)
    (g : ℝ) (hg : g ≤ 12846887531/1000000)
    (hC : ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC
      (Root.LL20.halfLaw (LL20_low_nonempty (low_of_firstBand hp)
        (weilBound_of_target hW p (by omega)))).weight (Cx.collKer (p := p) Root.LL20))‖ ≤
          (1 / Real.sqrt p)*(18594798/1000000)) :
    let W := weilBound_of_target hW p (by omega : p ≠ 2)
    let hne := LL20_low_nonempty (low_of_firstBand hp) W
    let he := LL20_low_graphCountError (low_of_firstBand hp)
    let r := 1 / Real.sqrt p
    let N := ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC (Root.LL20.halfLaw hne).weight
      (Cx.nsKer (p := p) Root.LL20))‖
    let C := ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC (Root.LL20.halfLaw hne).weight
      (Cx.collKer (p := p) Root.LL20))‖
    let L := graphPinned W Root.LL20.halfGraph (Root.LL20.half_nonempty hne) he
    let e := l2Map (pinnedLaw L) (fun _ => 1)
    let H := l2Map (pinnedLaw L) (starFunction Root.LL20.Nset (starCoef (p := p) Root.LL20))
    let M := ‖H - ⟪e,H⟫_ℝ • e‖
    let z := ‖⟪e,H⟫_ℝ‖
    0 < 1-2*z-N-C ∧ 0 < 1-g*r ∧
      ((M+N+C)/(r*(1-2*z-N-C)))^2 / (1-g*r) < 252265000 :=
  LL20_first_physical_cap_of_low_geometry hp hp3 hW hMR h4
    (LL20_tables_of_integer_replay h hc hs) g hg hC

end Sarkozy.HistoricalForest
