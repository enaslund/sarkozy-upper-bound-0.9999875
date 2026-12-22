module

public import Supplement.SelectedOrdinaryJointClosing
public import Supplement.SelectedOrdinaryBasePhysical

/-! The ordinary two-layer L joint lower form on the genuine conditional
matching marginal, with its coefficient verified on all 310 selected bands. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Base
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.ExtractionK
  Sarkozy.JointRows Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperRecords Sarkozy.BlockRows
  Sarkozy.FiveType.TwoCoord Sarkozy.BlockInputs
open ReservedFold (cov cov_map norm_left_map)
variable {p : ℕ} [Fact p.Prime]

theorem joint_pair (lo : chartFloor≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (moving : Target.MovingRoot) {b : Flat p}
    (hb : Function.Injective b) (h4 : Sarkozy.Extraction.FourCycleBound p) (tbl : ∀d,Replayed d)
    (mom : ∀d,Centered (law (small_of_chart lo) W hb) d)
    (PE PF : FiniteLaw (Flat p×Flat p)) (pe : FlatPair PE b matchSign) (pf : FlatPair PF b sign) (f g : Flat p→ℝ) :
    let r := (√(p:ℝ))⁻¹
    let N := nrm (Thin.left PE)
    (-((347/2)*r)*(N f^2+N g^2)≤cov PE f f+cov PE g g+2*cov PF f g) := by
  intro r N
  let hp := small_of_chart lo
  let η := law hp W hb
  apply OrdinaryLayer.Joint.pair_of_chart r (11/10) (48/10) (251/250) (347/2) (by positivity) (by norm_num) (by norm_num) (by norm_num) η PE PF f g
  · intro u;exact (cov_error lo h3 W hb h4 false (tbl false) (mom false) PE pe u u).trans_eq (by change (11/10)*r*nrm η u*nrm η u=(11/10)*r*nrm η u^2;ring)
  · simpa only [chartPrice,ite_true] using cov_error lo h3 W hb h4 true (tbl true) (mom true) PF pf f g
  · exact matching_norm_tight hp W hb PE pe
  · exact OrdinaryLayer.Joint.strict_stars_base hp h3 W moving hb (cen η f) (cen η g) (expect_cen ..) (expect_cen ..)

theorem physical_joint (lo : chartFloor≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (moving : Target.MovingRoot) (tbl : ∀d,Replayed d)
    (mom : ∀b:Flat p,∀hb : Function.Injective b,∀d,Centered (law (small_of_chart lo) W hb) d) (n : TailNonempty p)
    (b : X p) (he : (nuOf (OrdinaryLayer.E n)).weight b≠0) :
    JointBlockLower (nubOf (OrdinaryLayer.E n) b) (matchCov (kernelOf (OrdinaryLayer.E n) (OrdinaryLayer.E n) b))
      (foldCov (nubOf (OrdinaryLayer.E n) b) (foldUnit (OrdinaryLayer.E n) (F n) b)) ((347/2)*(√(p:ℝ))⁻¹) := by
  classical
  let E := OrdinaryLayer.E n
  let D := F n
  have h20 : (2:ℝ)^20≤p := by exact_mod_cast (by norm_num : 2^20≤10^14).trans (small_of_chart lo)
  have hyp := (tail_upperDatumHyp p W h20 n).two0 .L
  have supp : GamSupported E D := hyp.supp
  have hex : ∀ σ : Equiv.Perm (Fin 3),∀ ω,E.weight (ω ∘ σ)=E.weight ω := hyp.exch
  have pos := (OrderedMiddle.ordinary .L (by decide) (small_of_chart lo) W n (le_refl _) b he).1
  rw [midDens_eq_ratio _ _ supp he] at pos
  have hf : (nuOf D).weight b≠0 := fun u=>by rw [u,zero_div] at pos;exact (Real.exp_pos _).not_ge pos
  have inj := middle_inj n b he
  have pe : FlatPair (OrdinaryLayer.pair E b) (read p b) matchSign := physical_pair n false b inj he
  have pf : FlatPair (OrdinaryLayer.pair D b) (read p b) sign := physical_pair n true b inj hf
  have four := DLK.fourCycleBound DLK.Incidence.fourCycle (show p≠2 by omega)
  intro f g
  have H := joint_pair lo h3 W moving inj four tbl (mom _ inj) _ _ pe pf (f ∘ (read p).symm) (g ∘ (read p).symm)
  rw [ReservedFold.fold_cov_eq _ _ supp he hf,ReservedFold.match_cov_eq _ hex he,ReservedFold.match_cov_eq _ hex he]
  simpa only [OrdinaryLayer.pair,cov_map,norm_left_map _ _ hex he,add_right_comm] using H

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem joint_prices : ∀ k : Fin 310,(347/2:ℚ) ≤ ((entry k).prices true .L).joint := by decide +kernel

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Base
