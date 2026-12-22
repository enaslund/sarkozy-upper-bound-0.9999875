module

public import Supplement.HistoricalWeights
public import Supplement.PartitionData20
public import Supplement.PartitionData22

@[expose] public section

/-! # Physical suboperators of explicitly replayed historical roots

A six-integer row contains the even and odd numerators for sizes 2, 3 and 4.
The polynomial multiplies each pair by the density and denominator of its own cut.
-/

namespace Sarkozy.HistoricalApplied

open Finset Extraction ExtractionK F3Kernel Labellings UpperCapsPaper HistoricalForest
open Supplement.AnchorPrice Supplement.PartitionData

/-- The coefficient for each size, with the 48-bit rounding scale and graph-wide factors. -/
noncomputable def rowPolynomial (H : OrientedGraph (Fin 36)) (q r : ℝ) (row : List ℕ) : ℝ :=
  ∑ k ∈ ({2,3,4} : Finset ℕ),
    dyadicPrice k (row.getD (2*(k-2)) 0) (row.getD (2*(k-2)+1) 0) *
      completionFactor H q 36 k * r^k

private theorem read_anchor {c : Cut} {rows : List (List ℕ)} {f : Basis → List ℕ}
    (h : (factors c).map f = rows) (j : Fin 19) :
    f (basisAt c j) = rows.getD j [] := by
  have hj : j.val < (factors c).length := by rw [(anchors_match c).1]; exact j.isLt
  subst rows
  simp only [basisAt, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by simpa using hj :
    j.val < ((factors c).map f).length), List.getElem_map]

private theorem polynomial_from_bins (H : OrientedGraph (Fin 36)) (q r : ℝ)
    (os : List LeafOutput) (even odd : LeafOutput → ℕ) {row : List ℕ}
    (hrow : [weightSum os 2 even, weightSum os 2 odd, weightSum os 3 even,
      weightSum os 3 odd, weightSum os 4 even, weightSum os 4 odd] = row) :
    partialPolynomial H q r os even odd = rowPolynomial H q r row := by
  subst row
  apply sum_congr rfl
  intro k hk
  rcases (show k = 2 ∨ k = 3 ∨ k = 4 by simpa only [mem_insert, mem_singleton] using hk) with
    rfl | rfl | rfl <;> rfl

/-- The packed payload and independently summed integer row for each cut. -/
def tokens : Cut → List ℕ
  | .ll20 => LL20Replay.tokens | .ll22 => LL22Replay.tokens

noncomputable def chunks (c : Cut) : List CertificateChunk :=
  [⟨tokens c, match c with | .ll20 => LL20Replay.summary | .ll22 => LL22Replay.summary⟩]

def rows : Cut → List (List ℕ)
  | .ll20 => LL20Replay.expected | .ll22 => LL22Replay.expected

private theorem accepted (c : Cut) : ChunksAccepted (constants c) 0 (chunks c) := by
  cases c <;> simp only [chunks, ChunksAccepted, constants, tokens, and_true]
  · exact LL20Replay.accepted
  · exact LL22Replay.accepted

private theorem integer_rows (c : Cut) : (factors c).map
    (fun a => replayWeights (constants c) a (tokens c)) = rows c := by
  cases c
  exacts [LL20Replay.weights_checked, LL22Replay.weights_checked]

/-- Evaluate a singleton chunk's physical polynomial from its checked six-integer rows. -/
theorem polynomial_of_replay (c : Cut) (toks : List ℕ) (summary : Summary) (data : List (List ℕ))
    (hw : (factors c).map (fun a => replayWeights (constants c) a toks) = data) (j : Fin 19) (r : ℝ) :
    partialPolynomial c.graph (ll20Row j).1 r (chunksOutputs (constants c) 0 [⟨toks,summary⟩])
      (evenAt c j) (oddAt c j) = rowPolynomial c.graph (ll20Row j).1 r (data.getD j []) := by
  apply polynomial_from_bins
  have h := read_anchor hw j
  simp only [replayWeights, paritySum, replayProfiles, List.map_map, Function.comp_def,
    Bool.false_eq_true, ite_false, ite_true] at h
  simpa only [chunksOutputs, List.append_nil, weightSum, evenAt, oddAt] using h

/-- Exact parity numerators from the historical replay, at every tabulated anchor. -/
theorem polynomial_eq (c : Cut) (j : Fin 19) (r : ℝ) :
    partialPolynomial c.graph (ll20Row j).1 r (chunksOutputs (constants c) 0 (chunks c))
      (evenAt c j) (oddAt c j) =
    rowPolynomial c.graph (ll20Row j).1 r ((rows c).getD j []) :=
  polynomial_of_replay c (tokens c) _ (rows c) (integer_rows c) j r

open SpectralD in
/-- Both physical operator norms for LL20 historical roots 0 and 384, at all 19 anchors. -/
theorem LL20_operator (j : Fin 19) {p : ℕ} [Fact p.Prime] (hW : WeilBound (ZMod p))
    (h4 : FourCycleBound p) (hp : ((ll20Row j).1 : ℝ) ≤ p) :
    let hne := Root.LL20_low_nonempty (low_of_historical_anchor j hp) hW
    let μ := Root.LL20.halfLaw hne
    let K := partialKernel (p := p) LL20 (chunks .ll20) GraphData.equiv20 GraphData.sign20
    let B := rowPolynomial GraphData.graph20 (ll20Row j).1 (Real.sqrt p)⁻¹ (LL20Replay.expected.getD j [])
    ‖LinearMap.toContinuousLinearMap (Spectral.kernelOp μ K)‖ ≤ B ∧
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC μ.weight K)‖ ≤ B := by
  exact (polynomial_eq .ll20 j (Real.sqrt p)⁻¹) ▸ LL20_partial_weights (accepted .ll20) j hW h4 hp

open SpectralD in
/-- Both physical operator norms for LL22 historical roots 0 and 165, at all 19 anchors. -/
theorem LL22_operator (j : Fin 19) {p : ℕ} [Fact p.Prime] (hW : WeilBound (ZMod p))
    (h4 : FourCycleBound p) (hp : ((ll20Row j).1 : ℝ) ≤ p) :
    let hne := Root.LL22_low_nonempty (low_of_historical_anchor j hp) hW
    let μ := Root.LL22.halfLaw hne
    let K := partialKernel (p := p) LL22 (chunks .ll22) GraphData.equiv22 GraphData.sign22
    let B := rowPolynomial GraphData.graph22 (ll20Row j).1 (Real.sqrt p)⁻¹ (LL22Replay.expected.getD j [])
    ‖LinearMap.toContinuousLinearMap (Spectral.kernelOp μ K)‖ ≤ B ∧
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC μ.weight K)‖ ≤ B := by
  exact (polynomial_eq .ll22 j (Real.sqrt p)⁻¹) ▸ LL22_partial_weights (accepted .ll22) j hW h4 hp

/-- Upward-rounded physical coefficients for these four roots at the first anchor. -/
def firstCaps : Cut → List ℕ
  | .ll20 => [282269, 594278283816, 5066407129437765]
  | .ll22 => [170716, 567406006675, 92974325000297878]

private def firstEntry (c : Cut) (k : ℕ) : HistoricalSums.Entry :=
  let row := (rows c).getD 0 []
  ⟨2^47, k, row.getD (2*(k-2)) 0, row.getD (2*(k-2)+1) 0, (firstCaps c).getD (k-2) 0, 1⟩

private def count8 : Cut → ℕ | .ll20 => 12 | .ll22 => 0
private def count10 : Cut → ℕ | .ll20 => 24 | .ll22 => 36

private theorem first_checks (c : Cut) :
    ∀ t : Fin 3, HistoricalSums.priceCheck (count8 c) (count10 c) (firstEntry c (2+t.val)) = true := by
  cases c <;> decide +kernel

private theorem completed (c : Cut) (k : ℕ) (hk : k ∈ ({2,3,4} : Finset ℕ)) :
    let e := firstEntry c k
    dyadicPrice k e.evenSum e.oddSum * completionFactor c.graph ((2:ℝ)^47) 36 k ≤
      ((firstCaps c).getD (k-2) 0 : ℝ) := by
  intro e
  have he := HistoricalSums.priceCheck_sound (first_checks c ⟨k-2, by
    simp only [mem_insert, mem_singleton] at hk; omega⟩)
  have h2 : 2+(k-2) = k := by simp only [mem_insert, mem_singleton] at hk; omega
  simp only [h2] at he
  have hp : 0 < (e.anchor : ℝ) := by change 0 < (((2:ℕ)^47 : ℕ) : ℝ); positivity
  have hx : HistoricalSums.coefficient (count8 c) (count10 c) e =
      dyadicPrice k e.evenSum e.oddSum * completionFactor c.graph ((2:ℝ)^47) 36 k := by
    have hanchor : (e.anchor : ℝ) = (2:ℝ)^47 := by change (((2^47:ℕ):ℝ)) = _; norm_num
    cases c
    · rw [show count8 .ll20 = 12 by rfl, show count10 .ll20 = 24 by rfl,
        historical_price_graph20 e hp, hanchor]
      unfold completionFactor
      exact (mul_div_assoc _ _ _)
    · rw [show count8 .ll22 = 0 by rfl, show count10 .ll22 = 36 by rfl,
        historical_price_graph22 e hp, hanchor]
      unfold completionFactor
      exact (mul_div_assoc _ _ _)
  rw [← hx]
  simpa only [e, firstEntry, Nat.cast_one, div_one] using he

def firstBound : Cut → ℚ
  | .ll20 => 2362/10^12 | .ll22 => 1558/10^12

/-- Numerical specialization valid for every p ≥ 2^47. The same large numerator
checks that price the paper's historical entries certify these six smaller coefficients. -/
theorem first_bound (c : Cut) {p : ℕ} (hp : (2:ℝ)^47 ≤ p) :
    rowPolynomial c.graph (2^47) (Real.sqrt p)⁻¹ ((rows c).getD 0 []) ≤ (firstBound c : ℝ) := by
  have hd : (11863283:ℝ)^2 ≤ p := (by norm_num : (11863283:ℝ)^2 ≤ 2^47).trans hp
  have hs : (11863283:ℝ) ≤ Real.sqrt (p:ℝ) := (Real.le_sqrt (by norm_num) (by positivity)).mpr hd
  have hr : (Real.sqrt (p:ℝ))⁻¹ ≤ 1/11863283 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hs
  have hupper :
      rowPolynomial c.graph (2^47) (Real.sqrt p)⁻¹ ((rows c).getD 0 []) ≤
      ∑ k ∈ ({2,3,4} : Finset ℕ), (((firstCaps c).getD (k-2) 0 : ℕ) : ℝ) *
          (1/11863283:ℝ)^k := by
    apply sum_le_sum
    intro k hk
    exact mul_le_mul (completed c k hk) (pow_le_pow_left₀ (by positivity) hr k)
      (by positivity) (by positivity)
  refine hupper.trans ?_
  cases c <;> norm_num [firstCaps, firstBound]

theorem first_anchor : ((ll20Row 0).1 : ℝ) = (2:ℝ)^47 := by
  exact_mod_cast (show (ll20Row 0).1 = (2:ℚ)^47 by decide +kernel)

open SpectralD in
/-- Explicit norm bound for the two LL20 roots, for every prime at or above 2^47. -/
theorem LL20_first {p : ℕ} [Fact p.Prime] (hW : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hp : (2:ℝ)^47 ≤ p) :
    let hne := Root.LL20_low_nonempty (low_of_historical_anchor 0 (first_anchor ▸ hp)) hW
    let μ := Root.LL20.halfLaw hne
    let K := partialKernel (p := p) LL20 (chunks .ll20) GraphData.equiv20 GraphData.sign20
    ‖LinearMap.toContinuousLinearMap (Spectral.kernelOp μ K)‖ ≤ 2362/(10:ℝ)^12 ∧
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC μ.weight K)‖ ≤ 2362/(10:ℝ)^12 := by
  have bound := LL20_operator 0 hW h4 (first_anchor ▸ hp)
  have h := first_bound .ll20 hp
  rw [← first_anchor] at h
  have hcap : (firstBound .ll20 : ℝ) = 2362/(10:ℝ)^12 := by norm_num [firstBound]
  exact ⟨bound.1.trans (h.trans_eq hcap), bound.2.trans (h.trans_eq hcap)⟩

open SpectralD in
/-- Explicit norm bound for the two LL22 roots, for every prime at or above 2^47. -/
theorem LL22_first {p : ℕ} [Fact p.Prime] (hW : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hp : (2:ℝ)^47 ≤ p) :
    let hne := Root.LL22_low_nonempty (low_of_historical_anchor 0 (first_anchor ▸ hp)) hW
    let μ := Root.LL22.halfLaw hne
    let K := partialKernel (p := p) LL22 (chunks .ll22) GraphData.equiv22 GraphData.sign22
    ‖LinearMap.toContinuousLinearMap (Spectral.kernelOp μ K)‖ ≤ 1558/(10:ℝ)^12 ∧
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC μ.weight K)‖ ≤ 1558/(10:ℝ)^12 := by
  have bound := LL22_operator 0 hW h4 (first_anchor ▸ hp)
  have h := first_bound .ll22 hp
  rw [← first_anchor] at h
  have hcap : (firstBound .ll22 : ℝ) = 1558/(10:ℝ)^12 := by norm_num [firstBound]
  exact ⟨bound.1.trans (h.trans_eq hcap), bound.2.trans (h.trans_eq hcap)⟩

end Sarkozy.HistoricalApplied
