module

public import Supplement.SelectedFoldLowReference
public import Supplement.SelectedUpperRowTwinNormalized

/-! The ordinary F matching form throughout the selected bands, including both
price constraints appearing in the selected row. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.MatchLow
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.ExtractionK
  Sarkozy.JointRows Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperRecords Sarkozy.BlockRows
  Sarkozy.FiveType.TwoCoord Sarkozy.BlockInputs
open LayerFold (Flat)
open ReservedFold (cov cov_map norm_left_map)
variable {p : ℕ} [Fact p.Prime]

noncomputable abbrev price : ℚ := 109/10

theorem pair_form (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (moving : Target.MovingRoot)
    {b : Flat p} (hb : Function.Injective b) (h4 : Sarkozy.Extraction.FourCycleBound p)
    (PE : FiniteLaw (Flat p×Flat p)) (pe : FlatPair PE b matchSign) (f g : Flat p→ℝ) :
    |cov PE f g|≤((price:ℝ)*(√(p:ℝ))⁻¹)*nrm (Thin.left PE) f*nrm (Thin.left PE) g := by
  let η := law hp W hb
  let r := (√(p:ℝ))⁻¹
  let u := kf η (Joint.sk p false) (cen η f) (cen η g)
  have hr : 0≤r := by positivity
  have rmax : r≤1/10000000 := RowFoldE.inv_sqrt_le hp
  have A := Joint.cov_error hp h3 W hb h4 false PE pe f g
  change |cov PE f g-u|≤2400000*r^2*nrm η f*nrm η g at A
  have B := strict_star hp h3 W moving hb (cen η f) (cen η g) (expect_cen _ _) (expect_cen _ _)
  have C := mul_le_mul (mul_le_mul_of_nonneg_left (RowsA.nrm_cen_le η f)
    (show 0≤1053/100*r by positivity)) (RowsA.nrm_cen_le η g) (FiveType.nrm_nonneg _ _)
    (mul_nonneg (by positivity) (FiveType.nrm_nonneg _ _))
  have B' : |u|≤1053/100*r*nrm η f*nrm η g := B.trans C
  have band : 2400000*r^2 + 1053/100*r≤1078/100*r := by
    nlinarith only [mul_le_mul_of_nonneg_right rmax hr,hr]
  have prod := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right band (FiveType.nrm_nonneg η f)) (FiveType.nrm_nonneg η g)
  have tri : |cov PE f g|≤|cov PE f g-u|+|u| := by simpa only [sub_zero] using abs_sub_le (cov PE f g) u 0
  have hcov : |cov PE f g|≤1078/100*r*nrm η f*nrm η g := by linarith only [A,B',prod,tri]
  let a : ℝ := 1001/1000
  have norm := matching_norm hp W hb PE pe
  have H := mul_le_mul (mul_le_mul_of_nonneg_left (norm f) (show 0≤1078/100*r by positivity)) (norm g)
    (FiveType.nrm_nonneg _ _) (mul_nonneg (by positivity) (mul_nonneg (by norm_num [a]) (FiveType.nrm_nonneg _ _)))
  apply (hcov.trans H).trans
  have t := mul_nonneg hr (mul_nonneg (FiveType.nrm_nonneg (Thin.left PE) f) (FiveType.nrm_nonneg (Thin.left PE) g))
  norm_num only [price,Rat.cast_div,Rat.cast_ofNat,Rat.cast_pow] 
  dsimp only [a,r] at *
  linarith only [t]

theorem physical (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (moving : Target.MovingRoot) (n : TailNonempty p)
    (b : X p) (he : (nuOf (Twin.E n)).weight b≠0) :
    FormBound (nubOf (Twin.E n) b) (matchCov (kernelOf (Twin.E n) (Twin.E n) b)) ((price:ℝ)*(√(p:ℝ))⁻¹) := by
  let E := Twin.E n
  have h20 : (2:ℝ)^20≤p := by exact_mod_cast (by norm_num : 2^20≤10^14).trans hp
  have hex : ∀ σ : Equiv.Perm (Fin 3),∀ ω,E.weight (ω ∘ σ)=E.weight ω :=
    ((tail_upperDatumHyp p W h20 n).two0 .F).exch
  have inj := middle_inj n b he
  have pe : FlatPair (pair E b) (read p b) matchSign := physical_pair n false b inj he
  have four := DLK.fourCycleBound DLK.Incidence.fourCycle (show p≠2 by omega)
  intro f g
  have H := pair_form hp h3 W moving inj four _ pe (f ∘ (read p).symm) (g ∘ (read p).symm)
  rw [ReservedFold.match_cov_eq _ hex he]
  simpa only [pair,cov_map,norm_left_map _ _ hex he] using H

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem prices : ∀ k : Fin 310, price ≤ min ((entry k).prices true .F).cE (bandOrd k .F).h := by decide +kernel

theorem selected (k : Fin 310) (lo : (bandOf k).1≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (moving : Target.MovingRoot) (n : TailNonempty p)
    (b : X p) (hb : (nuOf (Twin.E n)).weight b≠0) :
    FormBound (nubOf (Twin.E n) b) (matchCov (kernelOf (Twin.E n) (Twin.E n) b))
      (min (((entry k).prices true .F).cE:ℝ) ((bandOrd k .F).h:ℝ)*(√(p:ℝ))⁻¹) := by
  apply FormBound.mono (physical ((RowFoldE.band_prices k).1.trans lo) h3 W moving n b hb)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast prices k

end Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.MatchLow
