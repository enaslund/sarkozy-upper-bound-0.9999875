module

public import Supplement.HistoricalApplied
public import Supplement.ColumnData20
public import Supplement.ColumnData22

@[expose] public section

/-! # Complete nonstar operators on the last two cross-edge columns

The replayed roots have their first edge in columns 34 or 35. Every member of each
root class therefore lies in the indicated two-column graph. Equality of the checked
mass and the nonstar count on that graph proves exhaustiveness.
-/

namespace Sarkozy.HistoricalColumns

open Finset Extraction ExtractionK F3Kernel Labellings UpperCapsPaper HistoricalForest
open Supplement.AnchorPrice Supplement.PartitionData

/-- Cross edges in the two terminal columns in certificate coordinates. -/
def terminalEdges (G : Consts) := (decT G.ET).filter fun e => 34 ≤ e.2.val

def tokens : Cut → List ℕ
  | .ll20 => Columns20.tokens | .ll22 => Columns22.tokens

noncomputable def summary : Cut → Summary
  | .ll20 => Columns20.summary | .ll22 => Columns22.summary

noncomputable def chunks (c : Cut) : List CertificateChunk := [⟨tokens c, summary c⟩]

def rows : Cut → List (List ℕ)
  | .ll20 => Columns20.expected | .ll22 => Columns22.expected

theorem accepted (c : Cut) : ChunksAccepted (constants c) 0 (chunks c) := by
  cases c <;> simp only [chunks, ChunksAccepted, constants, tokens, summary, and_true]
  · exact Columns20.accepted
  · exact Columns22.accepted

private theorem first_le_present {G : Consts} (hT : G.WellFormedT) {k : ℕ} {c : Cyl}
    (hc : classRoot G k = some c) {a : Fin 36 × Fin 36} (ha : a ∈ decT c.pt) :
    Nat.shiftRight k 25 ≤ edgeRank a := by
  by_cases hb : Nat.land (Nat.shiftRight k 24) 1 = 0
  · obtain ⟨t⟩ := classRoot_B_key_parts hT hb hc
    rw [← t.firstKey]
    rw [t.present] at ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    exacts [le_rfl, t.rankF.le, t.rankG.le]
  · obtain ⟨t⟩ := classRoot_A_key_parts hT hb hc
    rw [← t.firstKey]
    exact t.first.2 _ ha

/-- A header bounds from below the rank of every edge in every set of its class. -/
theorem first_le_member {G : Consts} (hT : G.WellFormedT) {k : ℕ} {c : Cyl}
    (hc : classRoot G k = some c) {S : Finset (Fin 36 × Fin 36)}
    (hS : S ∈ cls (decT G.ET) (dec c).1 (dec c).2) {a} (ha : a ∈ S) :
    Nat.shiftRight k 25 ≤ edgeRank a := by
  obtain ⟨e, he, hcomp⟩ :=
    (IsCompressedDatum.of_mem_cls edgeRank (classRoot_compressed hT hc).2 hS).2
  have hmem : e ∈ (dec c).1 := by
    change e ∈ (decT c.pt, decT c.qt).1
    rcases hcomp with ⟨f, _, hf⟩ | ⟨_, g, g', _, _, hg⟩
    · rw [hf]; simp [datumA]
    · rw [hg]; simp [datumB]
  exact (first_le_present hT hc hmem).trans (he.2 _ ha)

private theorem terminal_keys (c : Cut) :
    ∀ k ∈ rootKeys (tokens c), 64*34 ≤ Nat.shiftRight k 25 := by
  have h : (rootKeys (tokens c)).all (fun k => decide (64*34 ≤ Nat.shiftRight k 25)) = true := by
    cases c
    · rw [tokens, Columns20.root_keys]; decide +kernel
    · rw [tokens, Columns22.root_keys]; decide +kernel
  exact fun k hk => of_decide_eq_true (List.all_eq_true.mp h k hk)

private theorem terminal_subset (c : Cut) :
    chunksFamily (constants c) (chunks c) ⊆ nonstars (terminalEdges (constants c)) := by
  let G := constants c
  have hT : G.WellFormedT := by cases c; exacts [LL20_wellFormedT, LL22_wellFormedT]
  intro S hS
  have hh : S ∈ rootFamily G (tokens c) := by
    simpa only [chunks, chunksFamily, union_empty] using hS
  obtain ⟨k, hk, d, hd, hSd⟩ := rootFamily_member_key hh
  obtain ⟨hsub, hn⟩ := mem_nonstars.mp (classRoot_nonstars hT hd hSd)
  refine mem_nonstars.mpr ⟨fun a ha => mem_filter.mpr ⟨hsub ha, ?_⟩, hn⟩
  have hlo := (terminal_keys c k hk).trans (first_le_member hT hd hSd ha)
  have hx := a.1.isLt
  unfold edgeRank at hlo
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem edge_mass (c : Cut) :
    nonstarMass (terminalEdges (constants c)) = (summary c).mass := by
  cases c
  · rw [summary, Columns20.counts.2]; decide +kernel
  · rw [summary, Columns22.counts.2]; decide +kernel

theorem LL20_nonstars_card : (nonstars (terminalEdges LL20)).card = 1046525 :=
  (card_nonstars_eq_mass _).trans ((edge_mass .ll20).trans Columns20.counts.2)

theorem LL22_nonstars_card : (nonstars (terminalEdges LL22)).card = 1046521 :=
  (card_nonstars_eq_mass _).trans ((edge_mass .ll22).trans Columns22.counts.2)

/-- The historical roots cover exactly all nonstars supported on columns 34 and 35. -/
theorem family_eq (c : Cut) :
    chunksFamily (constants c) (chunks c) = nonstars (terminalEdges (constants c)) := by
  let G := constants c
  have hM : MatrixWord G.EM := by cases c; exacts [LL20_matrixWordM, LL22_matrixWordM]
  have hT : G.WellFormedT := by cases c; exacts [LL20_wellFormedT, LL22_wellFormedT]
  have hG : G.Coherent := by cases c; exacts [LL20_coherent, LL22_coherent]
  apply eq_of_subset_of_card_le (terminal_subset c)
  rw [card_nonstars_eq_mass, edge_mass, ← chunks_mass_card hM hT hG (accepted c)]
  simp [chunksMass, chunks]

/-- The operator kernel on the specified cross edges, at the full physical half law. -/
noncomputable def kernel {V : Type*} {p : ℕ} [Fact p.Prime] (G : Consts)
    (e : Fin 36 ≃ V) (sgn : Fin 36 → Fin 36 → ℤ) (x y : V → ZMod p) : ℝ :=
  ∑ S ∈ nonstars (terminalEdges G), ∏ a ∈ S, chiPair sgn a (x ∘ e) (y ∘ e)

theorem kernel_eq (c : Cut) {V : Type*} {p : ℕ} [Fact p.Prime]
    (e : Fin 36 ≃ V) (sgn : Fin 36 → Fin 36 → ℤ) :
    partialKernel (p := p) (constants c) (chunks c) e sgn = kernel (constants c) e sgn := by
  funext x y
  unfold partialKernel kernel
  rw [family_eq]


private theorem polynomial_eq (c : Cut) (j : Fin 19) (r : ℝ) :
    partialPolynomial c.graph (ll20Row j).1 r (chunksOutputs (constants c) 0 (chunks c))
      (evenAt c j) (oddAt c j) =
    HistoricalApplied.rowPolynomial c.graph (ll20Row j).1 r ((rows c).getD j []) := by
  apply HistoricalApplied.polynomial_of_replay
  cases c
  exacts [Columns20.weights_checked, Columns22.weights_checked]

open SpectralD in
/-- Both norms on the physical LL20 half law for the complete two-column nonstar kernel. -/
theorem LL20_operator (j : Fin 19) {p : ℕ} [Fact p.Prime] (hW : WeilBound (ZMod p))
    (h4 : FourCycleBound p) (hp : ((ll20Row j).1 : ℝ) ≤ p) :
    let hne := Root.LL20_low_nonempty (low_of_historical_anchor j hp) hW
    let μ := Root.LL20.halfLaw hne
    let K := kernel (p := p) LL20 GraphData.equiv20 GraphData.sign20
    let B := HistoricalApplied.rowPolynomial GraphData.graph20 (ll20Row j).1 (Real.sqrt p)⁻¹
      (Columns20.expected.getD j [])
    ‖LinearMap.toContinuousLinearMap (Spectral.kernelOp μ K)‖ ≤ B ∧
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC μ.weight K)‖ ≤ B := by
  have hh := LL20_partial_weights (accepted .ll20) j hW h4 hp
  exact (kernel_eq (p := p) .ll20 GraphData.equiv20 GraphData.sign20) ▸ (polynomial_eq .ll20 j (Real.sqrt p)⁻¹) ▸ hh

open SpectralD in
/-- Both norms on the physical LL22 half law for the complete two-column nonstar kernel. -/
theorem LL22_operator (j : Fin 19) {p : ℕ} [Fact p.Prime] (hW : WeilBound (ZMod p))
    (h4 : FourCycleBound p) (hp : ((ll20Row j).1 : ℝ) ≤ p) :
    let hne := Root.LL22_low_nonempty (low_of_historical_anchor j hp) hW
    let μ := Root.LL22.halfLaw hne
    let K := kernel (p := p) LL22 GraphData.equiv22 GraphData.sign22
    let B := HistoricalApplied.rowPolynomial GraphData.graph22 (ll20Row j).1 (Real.sqrt p)⁻¹
      (Columns22.expected.getD j [])
    ‖LinearMap.toContinuousLinearMap (Spectral.kernelOp μ K)‖ ≤ B ∧
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC μ.weight K)‖ ≤ B := by
  have hh := LL22_partial_weights (accepted .ll22) j hW h4 hp
  exact (kernel_eq (p := p) .ll22 GraphData.equiv22 GraphData.sign22) ▸ (polynomial_eq .ll22 j (Real.sqrt p)⁻¹) ▸ hh


/-- Integer ceilings for the quadratic coefficients at the first anchor. -/
def quadraticCap : Cut → ℕ | .ll20 => 29501 | .ll22 => 25906

private def firstEntry (c : Cut) : HistoricalSums.Entry :=
  let row := (rows c).getD 0 []
  ⟨2^47, 2, row.getD 0 0, row.getD 1 0, quadraticCap c, 1⟩

private def count8 : Cut → ℕ | .ll20 => 12 | .ll22 => 0
private def count10 : Cut → ℕ | .ll20 => 24 | .ll22 => 36

private theorem checked_cap (c : Cut) :
    HistoricalSums.priceCheck (count8 c) (count10 c) (firstEntry c) = true := by
  cases c <;> decide +kernel

private theorem completed_cap (c : Cut) :
    let e := firstEntry c
    dyadicPrice 2 e.evenSum e.oddSum * completionFactor c.graph ((2:ℝ)^47) 36 2 ≤
      (quadraticCap c : ℝ) := by
  intro e
  have he := HistoricalSums.priceCheck_sound (checked_cap c)
  have hp : 0 < (e.anchor : ℝ) := by change 0 < (((2:ℕ)^47 : ℕ) : ℝ); positivity
  have hanchor : (e.anchor : ℝ) = (2:ℝ)^47 := by change (((2^47:ℕ):ℝ)) = _; norm_num
  have hx : HistoricalSums.coefficient (count8 c) (count10 c) e =
      dyadicPrice 2 e.evenSum e.oddSum * completionFactor c.graph ((2:ℝ)^47) 36 2 := by
    cases c
    · rw [show count8 .ll20 = 12 by rfl, show count10 .ll20 = 24 by rfl,
        historical_price_graph20 e hp, hanchor]
      exact mul_div_assoc _ _ _
    · rw [show count8 .ll22 = 0 by rfl, show count10 .ll22 = 36 by rfl,
        historical_price_graph22 e hp, hanchor]
      exact mul_div_assoc _ _ _
  rw [← hx]
  simpa only [e, firstEntry, Nat.cast_one, div_one] using he

private theorem only_quadratic (c : Cut) :
    (rows c).getD 0 [] = [(firstEntry c).evenSum, (firstEntry c).oddSum, 0, 0, 0, 0] := by
  cases c <;> decide +kernel

private theorem quadratic_row (H : OrientedGraph (Fin 36)) (q r : ℝ) (ev od : ℕ) :
    HistoricalApplied.rowPolynomial H q r [ev,od,0,0,0,0] =
      dyadicPrice 2 ev od * completionFactor H q 36 2 * r^2 := by
  have hz (k : ℕ) : dyadicPrice k 0 0 = 0 := by simp [dyadicPrice]
  norm_num [HistoricalApplied.rowPolynomial, List.getD, hz]

theorem first_anchor : ((ll20Row 0).1 : ℝ) = (2:ℝ)^47 := by
  exact_mod_cast (show (ll20Row 0).1 = (2:ℚ)^47 by decide +kernel)

theorem quadratic_bound (c : Cut) (p : ℕ) :
    HistoricalApplied.rowPolynomial c.graph (ll20Row 0).1 (Real.sqrt p)⁻¹ ((rows c).getD 0 []) ≤
      (quadraticCap c : ℝ) / p := by
  rw [only_quadratic, quadratic_row, first_anchor, inv_pow, Real.sq_sqrt (by positivity), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (completed_cap c) (by positivity)

open SpectralD in
/-- At every prime at or above the first anchor, the two-column LL20 operator costs at most 29501/p. -/
theorem LL20_quadratic {p : ℕ} [Fact p.Prime] (hW : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hp : (2:ℝ)^47 ≤ p) :
    let hne := Root.LL20_low_nonempty (low_of_historical_anchor 0 (first_anchor ▸ hp)) hW
    let μ := Root.LL20.halfLaw hne
    let K := kernel (p := p) LL20 GraphData.equiv20 GraphData.sign20
    ‖LinearMap.toContinuousLinearMap (Spectral.kernelOp μ K)‖ ≤ 29501/(p:ℝ) ∧
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC μ.weight K)‖ ≤ 29501/(p:ℝ) := by
  have h := LL20_operator 0 hW h4 (first_anchor ▸ hp)
  have hb := quadratic_bound .ll20 p
  exact ⟨h.1.trans hb, h.2.trans hb⟩

open SpectralD in
/-- At every prime at or above the first anchor, the two-column LL22 operator costs at most 25906/p. -/
theorem LL22_quadratic {p : ℕ} [Fact p.Prime] (hW : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hp : (2:ℝ)^47 ≤ p) :
    let hne := Root.LL22_low_nonempty (low_of_historical_anchor 0 (first_anchor ▸ hp)) hW
    let μ := Root.LL22.halfLaw hne
    let K := kernel (p := p) LL22 GraphData.equiv22 GraphData.sign22
    ‖LinearMap.toContinuousLinearMap (Spectral.kernelOp μ K)‖ ≤ 25906/(p:ℝ) ∧
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC μ.weight K)‖ ≤ 25906/(p:ℝ) := by
  have h := LL22_operator 0 hW h4 (first_anchor ▸ hp)
  have hb := quadratic_bound .ll22 p
  exact ⟨h.1.trans hb, h.2.trans hb⟩

end Sarkozy.HistoricalColumns
