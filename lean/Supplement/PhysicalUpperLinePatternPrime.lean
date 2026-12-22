module

public import Supplement.PhysicalUpperLinePatternTests

/-! Both one-prime forms and their old norms are invariant under the exact
re-indexing of LR or RL emitted tests. No comparison between the two
different dense mixture laws is required. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.LinePattern

open Finset Matrix Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperComparison Sarkozy.Labellings
  Sarkozy.F7Repair EmittedTensor

variable (s : Bool) (φ ψ : pattern (LineSwap.state s))
variable {ι : Type} (pr : ι → ℕ) [∀ i,Fact (pr i).Prime]
    (hn : UpperNonempty pr)
    (P : ∀ i,FiniteLaw (DenseMerge.FullSites s → ZMod (pr i)))

private theorem read_reindex (i : ι) (x : DenseMerge.FullSites s → ZMod (pr i)) :
    (reindex s φ ψ (read ψ x).1,reindex s φ ψ (read ψ x).2) = read φ x :=
  Prod.ext (reindex_half s φ ψ (layerOf x 0)) (reindex_half s φ ψ (layerOf x 1))

/-- The full emitted pair, including both ordered layers, is the pushforward
of the representative pair under the same map on its two outputs. -/
theorem pair_reindex (i : ι) :
    pair φ pr P i = (pair ψ pr P i).map (fun z => (reindex s φ ψ z.1,reindex s φ ψ z.2)) := by
  apply law_eq_of_expect
  intro f
  simp only [pair,FiniteLaw.expect_map]
  exact (P i).expect_congr fun x => congrArg f (read_reindex s φ ψ pr i x).symm

theorem matrix_reindex (i : ι) (u v : Output (pr i) → ℝ) :
    u ⬝ᵥ (Nine.Strict.matrixOf (pair φ pr P i) *ᵥ v) =
      (u ∘ reindex s φ ψ) ⬝ᵥ (Nine.Strict.matrixOf (pair ψ pr P i) *ᵥ (v ∘ reindex s φ ψ)) := by
  simp only [Nine.Strict.matrix_form,pairForm_apply,pair_reindex s φ ψ pr P i,FiniteLaw.expect_map]
  rfl

theorem marginal_expect (i : ι) (f : Output (pr i) → ℝ) :
    (marginal φ pr hn i).expect f = (marginal ψ pr hn i).expect (f ∘ reindex s φ ψ) := by
  unfold marginal
  rw [←expect_fst,←expect_fst,pair_reindex s φ ψ pr (old pr hn) i,FiniteLaw.expect_map]
  rfl

theorem marginal_norm (i : ι) (u : Output (pr i) → ℝ) :
    Recentering.nrm (marginal φ pr hn i) u = Recentering.nrm (marginal ψ pr hn i) (u ∘ reindex s φ ψ) := by
  unfold Recentering.nrm Recentering.ip
  rw [marginal_expect s φ ψ pr hn]
  rfl

/-- The same centering, signed coefficients and radii verify another pattern
of this state on the fixed full law. The re-indexing need only agree on
emitted configurations, including when an output has zero mass. -/
def transferSigned (price : Bool → ℝ) (G : SignedBounds ψ pr hn P price) : SignedBounds φ pr hn P price where
  oldRadius := G.oldRadius
  old_nonneg := G.old_nonneg
  radius_le_one := G.radius_le_one
  gate := G.gate
  oldForm i u v hu hv := by
    rw [marginal_expect s φ ψ pr hn] at hu hv
    rw [matrix_reindex s φ ψ pr (old pr hn) i,marginal_norm s φ ψ pr hn i,marginal_norm s φ ψ pr hn i]
    exact G.oldForm i _ _ hu hv
  single i skew u v hu hv := by
    rw [marginal_expect s φ ψ pr hn] at hu hv
    have e := G.single i skew _ _ hu hv
    unfold NormBoundsPaper2.chg1 at e ⊢
    simpa only [matrix_reindex s φ ψ pr P i,matrix_reindex s φ ψ pr (old pr hn) i,
      marginal_norm s φ ψ pr hn i] using e

end Sarkozy.RecordInduction.UpperRepair.LinePattern
