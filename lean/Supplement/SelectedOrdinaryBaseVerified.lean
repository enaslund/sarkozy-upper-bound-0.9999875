module

public import Supplement.SelectedOrdinaryBaseJoint
public import Supplement.SelectedOrdinaryCompressedTotals
public import Supplement.SelectedOrdinarySingleVerified

/-! Ordinary two-layer L matching, folded and coupled operator inequalities at
every selected prime. All three use the strict pinned partition and charge both
test functions to the physical matching marginal at each positive middle. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Base
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.FiveType.TwoCoord Sarkozy.Labellings
  Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperRecords Sarkozy.BlockRows Sarkozy.BlockInputs
variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floors : ∀k : Fin 310,chartFloor≤(bandOf k).1 := by decide +kernel

theorem replayed (d : Bool) : Replayed d := (Compressed.price_total d).le

theorem raw (lo : chartFloor≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b) (d : Bool) :
    PerpBound (law (small_of_chart lo) W hb) (Sarkozy.JointRows.Coll.rawKer (matrix d)) (rawPrice d*(√(p:ℝ))⁻¹) :=
  raw_of_total (small_of_chart lo) h3 W hb d (scalar h3 d)
    (DLK.fourCycleBound DLK.Incidence.fourCycle (by omega)) (replayed d)

theorem centered (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (weil : Target.Weil) (moving : Target.MovingRoot)
    {b : Flat p} (hb : Function.Injective b) (d : Bool) : Centered (law hp W hb) d := by
  obtain ⟨l,r⟩:=Single.centered hp h3 W weil moving hb d
  have le : (850:ℝ)*(√(p:ℝ))⁻¹≤1000*(√(p:ℝ))⁻¹ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  exact ⟨l.trans le,r.trans le⟩

theorem selected_matching (k : Fin 310) (lo : (bandOf k).1≤p) (h3 : p%4=3) (W : WeilBound (ZMod p))
    (weil : Target.Weil) (moving : Target.MovingRoot) (n : TailNonempty p) (b : X p) (hb : (nuOf (E n)).weight b≠0) :
    FormBound (nubOf (E n) b) (matchCov (kernelOf (E n) (E n) b))
      (min (((entry k).prices true .L).cE:ℝ) ((bandOrd k .L).h:ℝ)*(√(p:ℝ))⁻¹) := by
  let floor := (floors k).trans lo
  apply FormBound.mono (physical_match floor h3 W (replayed false)
    (fun _ hb=>centered (small_of_chart floor) h3 W weil moving hb false) n b hb)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have q := (Rat.cast_le (K:=ℝ)).mpr (prices k).1
  push_cast at q
  exact q

theorem selected_fold (k : Fin 310) (lo : (bandOf k).1≤p) (h3 : p%4=3) (W : WeilBound (ZMod p))
    (weil : Target.Weil) (moving : Target.MovingRoot) (n : TailNonempty p) (b : X p) (hb : (nuOf (E n)).weight b≠0) :
    FormBound (nubOf (E n) b) (foldCov (nubOf (E n) b) (foldUnit (E n) (F n) b))
      ((((entry k).prices true .L).cF:ℝ)*(√(p:ℝ))⁻¹) := by
  let floor := (floors k).trans lo
  apply FormBound.mono (physical_fold floor h3 W (replayed true)
    (fun _ hb=>centered (small_of_chart floor) h3 W weil moving hb true) n b hb)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (prices k).2

theorem selected_joint (k : Fin 310) (lo : (bandOf k).1≤p) (h3 : p%4=3) (W : WeilBound (ZMod p))
    (weil : Target.Weil) (moving : Target.MovingRoot) (n : TailNonempty p) (b : X p) (hb : (nuOf (E n)).weight b≠0) :
    JointBlockLower (nubOf (E n) b) (matchCov (kernelOf (E n) (E n) b)) (foldCov (nubOf (E n) b) (foldUnit (E n) (F n) b))
      ((((entry k).prices true .L).joint:ℝ)*(√(p:ℝ))⁻¹) := by
  let floor := (floors k).trans lo
  apply JointBlockLower.mono (physical_joint floor h3 W moving replayed
    (fun _ hb=>centered (small_of_chart floor) h3 W weil moving hb) n b hb)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have q := (Rat.cast_le (K:=ℝ)).mpr (joint_prices k)
  push_cast at q
  exact q

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Base
