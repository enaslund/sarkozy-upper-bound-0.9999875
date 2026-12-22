module

public import Supplement.SelectedUpperRowOrdinaryLayerChart
public import Supplement.SelectedUpperRowOrdinaryLayerReference

/-! Recovery of the two honest conditional pair laws and their covariance
forms. Both functions are measured in the matching conditional marginal. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.ExtractionK
  Sarkozy.JointRows Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperRecords Sarkozy.BlockRows
  Sarkozy.FiveType.TwoCoord Sarkozy.BlockInputs
open ReservedFold (cov cov_map norm_left_map)
variable {p : ℕ} [Fact p.Prime]

theorem pair_form (hp : cutoff≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p}
    (hb : Function.Injective b) (s : Bool) (frame : ScalarFrame p s) (h4 : Sarkozy.Extraction.FourCycleBound p)
    (M P : FiniteLaw (Flat p×Flat p)) (hM : FlatPair M b matchSign) (hP : FlatPair P b (matrix s)) (f g : Flat p→ℝ) :
    |cov P f g| ≤ ((lead s+1)*(√(p:ℝ))⁻¹)*nrm (Thin.left M) f*nrm (Thin.left M) g := by
  let μ := law hp W hb
  let K := Coll.rawKer (F:=ZMod p) (matrix s)
  obtain ⟨q,q0,h⟩ := scaled hp W hb (matrix s) (signs s) P hP
  obtain ⟨_,eq⟩ := PinnedSites.expectation q0 h
  have bound := normalized_of_raw hp W hb s (raw hp h3 W hb s frame h4) f g
  change |kf μ (RowsA.chartKernel μ K) f g|≤_ at bound
  rw [chart_form,dens1_moment,dens2_moment,eq,eq,eq] at bound
  simp only [mul_one,one_mul] at bound
  have pos : 0≤lead s := by cases s <;> norm_num [lead]
  have H := mul_le_mul (mul_le_mul_of_nonneg_left (matching_norm hp W hb M hM f)
    (show 0≤(lead s+3/5)*(√(p:ℝ))⁻¹ by positivity)) (matching_norm hp W hb M hM g)
    (FiveType.nrm_nonneg _ _) (mul_nonneg (by positivity) (mul_nonneg (by norm_num) (FiveType.nrm_nonneg _ _)))
  change |cov P f g|≤_ at bound
  apply (bound.trans H).trans
  have nn := mul_nonneg (show 0≤(√(p:ℝ))⁻¹ by positivity)
    (mul_nonneg (FiveType.nrm_nonneg (Thin.left M) f) (FiveType.nrm_nonneg (Thin.left M) g))
  cases s <;> norm_num only [lead,Bool.false_eq_true,ite_false,ite_true] <;> linarith only [nn]

theorem physical_fold_of_frame (hp : cutoff≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (frame : ScalarFrame p true)
    (n : TailNonempty p) (b : X p) (he : (nuOf (E n)).weight b≠0) :
    FormBound (nubOf (E n) b) (foldCov (nubOf (E n) b) (foldUnit (E n) (F n) b)) (175*(√(p:ℝ))⁻¹) := by
  let M := E n
  let D := F n
  have h20 : (2:ℝ)^20≤p := by exact_mod_cast (by norm_num : 2^20≤10^14).trans (small hp)
  have hyp := (tail_upperDatumHyp p W h20 n).two0 .L
  have supp : GamSupported M D := hyp.supp
  have hex : ∀ σ : Equiv.Perm (Fin 3),∀ ω,M.weight (ω ∘ σ)=M.weight ω := hyp.exch
  have pos := (OrderedMiddle.ordinary .L (by decide) (small hp) W n (le_refl _) b he).1
  rw [midDens_eq_ratio _ _ supp he] at pos
  have hf : (nuOf D).weight b≠0 := fun u=>by rw [u,zero_div] at pos;exact (Real.exp_pos _).not_ge pos
  have inj := middle_inj n b he
  have pe : FlatPair (pair M b) (read p b) matchSign := physical_pair n false b inj he
  have pf : FlatPair (pair D b) (read p b) sign := physical_pair n true b inj hf
  have four := DLK.fourCycleBound DLK.Incidence.fourCycle (show p≠2 by omega)
  intro f g
  have H := pair_form hp h3 W inj true frame four _ _ pe pf (f ∘ (read p).symm) (g ∘ (read p).symm)
  rw [ReservedFold.fold_cov_eq _ _ supp he hf]
  norm_num only [lead,ite_true,show (174:ℝ)+1=175 by norm_num] at H
  simpa only [pair,cov_map,norm_left_map _ _ hex he] using H

theorem physical_match_of_frame (hp : cutoff≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (frame : ScalarFrame p false)
    (n : TailNonempty p) (b : X p) (he : (nuOf (E n)).weight b≠0) :
    FormBound (nubOf (E n) b) (matchCov (kernelOf (E n) (E n) b)) (85*(√(p:ℝ))⁻¹) := by
  let M := E n
  have h20 : (2:ℝ)^20≤p := by exact_mod_cast (by norm_num : 2^20≤10^14).trans (small hp)
  have hex : ∀ σ : Equiv.Perm (Fin 3),∀ ω,M.weight (ω ∘ σ)=M.weight ω := ((tail_upperDatumHyp p W h20 n).two0 .L).exch
  have inj := middle_inj n b he
  have pe : FlatPair (pair M b) (read p b) matchSign := physical_pair n false b inj he
  have four := DLK.fourCycleBound DLK.Incidence.fourCycle (show p≠2 by omega)
  intro f g
  have H := pair_form hp h3 W inj false frame four _ _ pe pe (f ∘ (read p).symm) (g ∘ (read p).symm)
  rw [ReservedFold.match_cov_eq _ hex he]
  norm_num only [lead,Bool.false_eq_true,ite_false,show (84:ℝ)+1=85 by norm_num] at H
  simpa only [pair,cov_map,norm_left_map _ _ hex he] using H

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem prices : ∀k : Fin 310, (85:ℚ) ≤ min ((entry k).prices true .L).cE (bandOrd k .L).h ∧
    (175:ℚ)≤((entry k).prices true .L).cF := by decide +kernel

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer
