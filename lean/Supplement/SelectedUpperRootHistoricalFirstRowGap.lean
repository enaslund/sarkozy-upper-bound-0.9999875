module

public import Supplement.SelectedUpperRootHistoricalFirstRowRegression

/-! The reviewer's single LL20 endpoint after the checked prefix and suffix.
Exactly six price comparisons are required on the remaining ordered stream. -/
@[expose] public section
namespace Sarkozy.HistoricalHigh
open F3Kernel HistoricalAssembly HistoricalForest HistoricalFull HistoricalFull.FourColumns
open Supplement.AnchorPrice UpperCapsPaper

/-- Decode the unverified interval once. Coverage and all six prices refer
to these very leaves, with exactly the unused allowance for this anchor. -/
noncomputable def acceptsLL20GapAnchor (j : Fin 19) (blocks : List (List ℕ)) : Bool :=
  let lo := headEnd .ll20
  match readChunks LL20 lo blocks with
  | none => false
  | some cs =>
    let os := chunksOutputs LL20 lo cs
    decide (chunksLast lo cs ≤ startKey ∧ chunksMass cs = gapMass .ll20 ∧
      ∀ i b, totals .ll20 os j i b ≤ lowRoom .ll20 j i b)

/-- A reader checking just the first published row may use `j = 2`.
Lean supplies the initial and terminal forests and all their charges. -/
theorem full_anchor_of_gap {j : Fin 19} {blocks : List (List ℕ)}
    (pass : acceptsLL20GapAnchor j blocks = true) : ∃ full, acceptsLL20Anchor j full = true := by
  unfold acceptsLL20GapAnchor at pass
  cases hc : readChunks LL20 (headEnd .ll20) blocks with
  | none => simp only [hc,Bool.false_eq_true] at pass
  | some cs =>
    simp only [hc,decide_eq_true_eq] at pass
    obtain ⟨ord,hm,hp⟩ := pass
    let lo := headEnd .ll20
    let os := chunksOutputs LL20 lo cs
    let cost := totals .ll20 os
    let hi := fun j i b => charge .ll20 j i b os
    have gap : Span .ll20 lo (chunksLast lo cs) (gapMass .ll20) cost hi :=
      ⟨cs,⟨readChunks_accepted hc,rfl,hm,rfl⟩,fun _ _ _ => rfl⟩
    obtain ⟨pref,hpref,_⟩ := prefix_of_gap gap
    let last := suffix .ll20
    let full := hpref.append (last.verified _ (ord.trans (starts_after .ll20)))
    have mass : chunksMass (pref++last.chunks) = 2^384-147001 := by
      rw [full.mass_eq,LL20_remainingMass,checked_mass]
      decide +kernel
    have budget (i : Fin 3) (b : Bool) :
        totals .ll20 (chunksOutputs LL20 0 (pref++last.chunks)) j i b ≤ book .ll20 j i b := by
      have h := hp i b
      have room := (head_within .ll20).1 j i b
      have endRoom := within_book .ll20 j i b
      have prices := congrFun (congrFun (congrFun full.prices j) i) b
      change totals .ll20 _ j i b = headLow .ll20 j i b + cost j i b + last.prices j i b at prices
      change cost j i b ≤ lowRoom .ll20 j i b at h
      unfold lowRoom HistoricalFull.residual at h
      unfold HistoricalFull.residual at room
      change last.prices j i b ≤ book .ll20 j i b at endRoom
      change headLow .ll20 j i b ≤ book .ll20 j i b - last.prices j i b at room
      change cost j i b ≤ book .ll20 j i b - last.prices j i b - headLow .ll20 j i b at h
      apply prices.le.trans
      exact (Nat.add_le_add_right (Nat.add_le_add_left h _) _).trans_eq (by
        rw [Nat.add_sub_of_le room,Nat.sub_add_cancel endRoom])
    refine ⟨(pref++last.chunks).map CertificateChunk.tokens,?_⟩
    simp only [acceptsLL20Anchor,readChunks_of_accepted (G:=LL20) full.accepted,decide_eq_true_eq]
    exact ⟨mass,fun i => ⟨budget i false,budget i true⟩⟩

open Sarkozy.Labellings Sarkozy.SpectralD Sarkozy.UpperCapsPaper.StarPivot in
/-- At the first LL20 anchor the same six residual sums prove the two original
nonstar operator estimates and the repaired physical scalar, using the
elementary four-cycle bound. -/
theorem first_row_of_gap {blocks : List (List ℕ)} (pass : acceptsLL20GapAnchor 2 blocks = true)
    {p : ℕ} [Fact p.Prime] (hp : firstBand ≤ p) (hp3 : p%4=3) (w : Target.Weil) (moving : Target.MovingRoot) :
    let W := weilBound_of_target w p (by omega : p≠2)
    let hne := Root.LL20_low_nonempty (low_of_firstBand hp) W
    let r := 1/Real.sqrt p
    ‖LinearMap.toContinuousLinearMap (Cx.nsOp Root.LL20 hne)‖ ≤ r*FirstRowReview.nonstarPrice r ∧
    ‖LinearMap.toContinuousLinearMap (Cx.kernelOpC (Root.LL20.halfLaw hne).weight
      (Cx.nsKer (p:=p) Root.LL20))‖ ≤ r*FirstRowReview.nonstarPrice r ∧ FirstRowBound hp w := by
  intro W hne r
  obtain ⟨_,full⟩ := full_anchor_of_gap pass
  have ops := FirstRowReview.exact_nonstar_operators full hp W hne
  exact ⟨ops.1,ops.2,LL20_first_cap_of_six full hp hp3 w moving
    (DLK.fourCycleBound DLK.Incidence.fourCycle (by omega : p≠2))⟩

/-- The first 96 cylinders' share of the first LL20 anchor's six integer
budgets, rounded down to parts per million. The exact charges use every
verified leaf in these cylinders. -/
def firstHeadPPM (i : Fin 3) (odd : Bool) : ℕ :=
  if odd then ![2512,74283,115004] i else ![734,70423,123838] i

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem first_head_receipt (i : Fin 3) (b : Bool) :
    let full := book .ll20 2 i b
    firstHeadPPM i b * full ≤ 1000000 * headLow .ll20 2 i b ∧
    1000000 * headLow .ll20 2 i b < (firstHeadPPM i b+1) * full := by
  revert i b
  decide +kernel

end Sarkozy.HistoricalHigh
