module

public import Supplement.SelectedUpperRowTwinFoldNormalized

/-! The ordinary two-layer F folded covariance on the genuine conditional
matching marginal, with its coefficient verified on all 310 selected bands. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.Fold
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.ExtractionK
  Sarkozy.JointRows Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperRecords Sarkozy.BlockRows
  Sarkozy.FiveType.TwoCoord Sarkozy.BlockInputs
open LayerFold (Flat expectation)
open ReservedFold (cov cov_map norm_left_map)
variable {p : ℕ} [Fact p.Prime]

section Flat
variable (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)

include h3 in
theorem fold_covariance (h4 : Sarkozy.Extraction.FourCycleBound p) (P : FiniteLaw (Flat p×Flat p))
    (H : FlatPair P b sign) (f g : Flat p→ℝ) :
    |cov P f g|≤(238/10*(√(p:ℝ))⁻¹)*nrm (law hp W hb) f*nrm (law hp W hb) g := by
  let μ := law hp W hb
  let K := Coll.rawKer (F:=ZMod p) sign
  obtain ⟨q,q0,h⟩ := Twin.scaled hp W hb sign (by decide +kernel) P H
  obtain ⟨_,eq⟩ := expectation q0 h
  have form := normalized hp h3 W hb h4 f g
  change |kf μ (RowsA.chartKernel μ K) f g|≤_ at form
  rw [chart_form,dens1_moment,dens2_moment,eq,eq,eq] at form
  simpa only [ReservedFold.cov,mul_one,one_mul] using form

include hp h3 W hb in
theorem pair_form (h4 : Sarkozy.Extraction.FourCycleBound p) (E F : FiniteLaw (Flat p×Flat p))
    (hE : FlatPair E b matchSign) (hF : FlatPair F b sign) (f g : Flat p→ℝ) :
    |cov F f g| ≤ (24*(√(p:ℝ))⁻¹)*nrm (Thin.left E) f*nrm (Thin.left E) g := by
  apply (fold_covariance hp h3 W hb h4 F hF f g).trans
  have H := mul_le_mul (mul_le_mul_of_nonneg_left (matching_norm hp W hb E hE f)
    (show 0≤238/10*(√(p:ℝ))⁻¹ by positivity)) (matching_norm hp W hb E hE g)
      (FiveType.nrm_nonneg _ _) (mul_nonneg (by positivity) (mul_nonneg (by norm_num) (FiveType.nrm_nonneg _ _)))
  apply H.trans
  have pos := mul_nonneg (show 0≤(√(p:ℝ))⁻¹ by positivity)
    (mul_nonneg (FiveType.nrm_nonneg (Thin.left E) f) (FiveType.nrm_nonneg (Thin.left E) g))
  linarith only [pos]

end Flat

theorem physical (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (n : TailNonempty p)
    (b : X p) (he : (nuOf (Twin.E n)).weight b≠0) :
    FormBound (nubOf (Twin.E n) b)
      (foldCov (nubOf (Twin.E n) b) (foldUnit (Twin.E n) (F n) b)) ((24)*(√(p:ℝ))⁻¹) := by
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
  rw [ReservedFold.fold_cov_eq _ _ supp he hf]
  simpa only [pair,cov_map,norm_left_map _ _ hex he] using H

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem prices : ∀ k : Fin 310,(24:ℚ) ≤ ((entry k).prices true .F).cF := by decide +kernel

theorem selected (k : Fin 310) (lo : (bandOf k).1≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (n : TailNonempty p)
    (b : X p) (hb : (nuOf (Twin.E n)).weight b≠0) :
    FormBound (nubOf (Twin.E n) b) (foldCov (nubOf (Twin.E n) b) (foldUnit (Twin.E n) (F n) b))
      ((((entry k).prices true .F).cF:ℝ)*(√(p:ℝ))⁻¹) := by
  apply FormBound.mono (physical ((RowFoldE.band_prices k).1.trans lo) h3 W n b hb)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h := (Rat.cast_le (K:=ℝ)).mpr (prices k)
  push_cast at h
  exact h

end Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.Fold
