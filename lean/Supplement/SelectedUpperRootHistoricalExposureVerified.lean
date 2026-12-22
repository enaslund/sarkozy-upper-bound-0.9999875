module

public import Supplement.SelectedUpperRootHistoricalExposurePhysical
public import Supplement.SelectedUpperRootHistoricalExposureVariance
public import Supplement.SelectedUpperRootHistoricalExposureInduction

/-! The physical LL22 completion-variance bounds at the starts of the
three remaining dyadic intervals. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.Exposure
open Finset Sarkozy.Labellings Sarkozy.Spectral Sarkozy.SpectralC Sarkozy.SpectralD
open DegreeBounds
variable {p : ℕ} [Fact p.Prime]

/-- On the permitted labels of one vertex, its integer extension counts
have relative variance at most 1/125, 1/360 or 1/850, as appropriate. -/
theorem verified (i : I) (hp : HistoricalGrid.floor (stage i)≤p) (hw : WeilBound (ZMod p))
    (j : Site .layer) (x : Site .layer→ZMod p) (hx : x∈injLabellings (ZMod p) Root.LL22.halfGraph)
    (hN : Root.LL22.Ncount x≠0) : relativeVariance j x≤(localPrice i:ℝ) := by
  classical
  let D := Root.LL22
  let k := D.cut.flip j.val
  let A := univ.erase k
  let L := D.cut.half
  let x0 := D.glue x x
  let Φ := allowed j x
  let T := furtherNeighbours D.G L k
  have hΦ : (p:ℝ)≤1025*Φ.card := allowed_card i hp hw j x hx
  have hp0 : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hsize : 0<(Φ.card:ℝ) := by linarith
  let : Nonempty Φ := (card_pos.mp (by exact_mod_cast hsize)).coe_sort
  have hn : (pinned D.G L x0 A).Nonempty := erased_nonempty j x hx hN
  have ht : T.card=10 := further_card j
  let H := fun a : Φ=>(2:ℝ)^10*fraction D.G L x0 k A T a.val
  have hclose := (subset_estimate i hp hw D.G L x0 k card_slot.le hn (further_degrees j) Φ hΦ T (Subset.rfl)).2
  rw [ht] at hclose
  have hcost : (cost 10:ℝ)≤5000000 := by
    have h : cost 10≤5000000 := by decide +kernel
    exact_mod_cast h
  have hdev : l2 (FiniteLaw.uniform Φ) (fun a=>H a-1)≤(allowance i:ℝ) := by
    apply hclose.trans
    unfold allowance
    push_cast
    exact mul_le_mul hcost (rate i hp) rp_nonneg (by norm_num)
  have hc : ((pinned D.G L x0 A).card:ℝ) / 2^10 ≠ 0 := div_ne_zero (by exact_mod_cast (card_pos.mpr hn).ne') (by norm_num)
  apply local_variance i j x H hc _ hdev
  intro a
  rw [completions_eq_fraction j x hx a.val a.property]
  change ((pinned D.G L x0 A).card:ℝ)*fraction D.G L x0 k A T a.val=
    (((pinned D.G L x0 A).card:ℝ)/2^10)*(2^10*fraction D.G L x0 k A T a.val)
  ring

end Sarkozy.RecordInduction.UpperPrime.RootFrame.Exposure
