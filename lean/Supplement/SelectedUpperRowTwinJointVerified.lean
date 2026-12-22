module

public import Supplement.SelectedUpperRowTwinJointClosing

/-! The ordinary two-layer F joint lower form on the genuine conditional
matching marginal, with its coefficient verified on all 310 selected bands. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.Joint
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.ExtractionK
  Sarkozy.JointRows Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperRecords Sarkozy.BlockRows
  Sarkozy.FiveType.TwoCoord Sarkozy.BlockInputs
open LayerFold (Flat expectation)
open ReservedFold (cov cov_map norm_left_map)
variable {p : ℕ} [Fact p.Prime]

theorem physical (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (n : TailNonempty p)
    (b : X p) (he : (nuOf (Twin.E n)).weight b≠0) :
    JointBlockLower (nubOf (Twin.E n) b) (matchCov (kernelOf (Twin.E n) (Twin.E n) b))
      (foldCov (nubOf (Twin.E n) b) (foldUnit (Twin.E n) (F n) b)) ((271/10)*(√(p:ℝ))⁻¹) := by
  classical
  let E := Twin.E n
  let D := F n
  have h20 : (2:ℝ)^20≤p := by exact_mod_cast (by norm_num : 2^20≤10^14).trans hp
  have hyp := (tail_upperDatumHyp p W h20 n).two0 .F
  have supp : GamSupported E D := hyp.supp
  have hex : ∀ σ : Equiv.Perm (Fin 3),∀ ω,E.weight (ω ∘ σ)=E.weight ω := hyp.exch
  have pos := (OrderedMiddle.ordinary .F (by decide) hp W n (le_refl _) b he).1
  rw [midDens_eq_ratio _ _ supp he] at pos
  have hf : (nuOf D).weight b≠0 := fun u=>by rw [u,zero_div] at pos;exact (Real.exp_pos _).not_ge pos
  have inj := middle_inj n b he
  have pe : FlatPair (pair E b) (read p b) matchSign := physical_pair n false b inj he
  have pf : FlatPair (pair D b) (read p b) sign := physical_pair n true b inj hf
  have four := DLK.fourCycleBound DLK.Incidence.fourCycle (show p≠2 by omega)
  intro f g
  have H := pair_form hp h3 W inj four _ _ pe pf (f ∘ (read p).symm) (g ∘ (read p).symm)
  rw [ReservedFold.fold_cov_eq _ _ supp he hf,ReservedFold.match_cov_eq _ hex he,ReservedFold.match_cov_eq _ hex he]
  simpa only [pair,cov_map,norm_left_map _ _ hex he,add_right_comm] using H

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem prices : ∀ k : Fin 310,(271/10:ℚ) ≤ ((entry k).prices true .F).joint := by decide +kernel

theorem selected (k : Fin 310) (lo : (bandOf k).1≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (n : TailNonempty p)
    (b : X p) (hb : (nuOf (Twin.E n)).weight b≠0) :
    JointBlockLower (nubOf (Twin.E n) b) (matchCov (kernelOf (Twin.E n) (Twin.E n) b)) (foldCov (nubOf (Twin.E n) b) (foldUnit (Twin.E n) (F n) b))
      ((((entry k).prices true .F).joint:ℝ)*(√(p:ℝ))⁻¹) := by
  apply JointBlockLower.mono (physical ((RowFoldE.band_prices k).1.trans lo) h3 W n b hb)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h := (Rat.cast_le (K:=ℝ)).mpr (prices k)
  push_cast at h
  exact h

end Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.Joint
