module

public import Supplement.SelectedUpperRowLayerJointFlat
public import Supplement.SelectedUpperRowLayerJointRestriction
public import Supplement.SelectedUpperRowJointEstimate

/-! Transport of the signed independent-coordinate star block to the
reserved matching norm and the physical folded covariance. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.FiveType.TwoCoord Sarkozy.BlockInputs
  Sarkozy.JointRows Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperRecords Sarkozy.BlockRows Sarkozy.Labellings
open LayerCycles (X Y chart)
open ReservedFold (cov cov_map norm_left_map)
variable {p : ℕ} [Fact p.Prime]

noncomputable def physicalPrice (p : ℕ) (a : ℝ) : ℝ :=
  let r := (√(p:ℝ))⁻¹
  ((a*r/(1-61/(p:ℝ)) + 13365000*r^2)*(1+3005*r))/(1-1500*r)

theorem flat_bound (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (hb : Function.Injective (unc b)) {a : ℝ} (ha : 0≤a) (spectral : ProductLower hp h3 W b hb a)
    (E F : FiniteLaw (Flat p×Flat p)) (hE : FlatPair E b matchSign) (hF : FlatPair F b sign) (f g : Flat p→ℝ) :
    -(physicalPrice p a)*(nrm (Thin.left E) f^2+nrm (Thin.left E) g^2) ≤ cov E f f+2*cov F f g+cov E g g := by
  let r := (√(p:ℝ))⁻¹
  let μ := flatRef hp h3 W b hb
  let Z := RowsA.mass μ (Coll.rawKer matchSign)
  let I0 := 1-61/(p:ℝ)
  let L := 1-1500*r
  let C := a*r/I0+13365000*r^2
  let B := nrm μ f^2+nrm μ g^2
  let A := nrm (Thin.left E) f^2+nrm (Thin.left E) g^2
  let Q := cov E f f+2*cov F f g+cov E g g
  let st := RowsA.stForm μ (Coll.starKer matchSign) (Coll.starKer sign) (cen μ f) (cen μ g)
  have four := DLK.fourCycleBound DLK.Incidence.fourCycle (show p≠2 by omega)
  have flat := flat_error hp h3 W b hb four E F hE hF f g
  have raw := strict_lower hp h3 W b hb ha spectral f g
  change st-13365000*r^2*B≤Z*Q at flat
  change -(a*r/I0)*B ≤ st at raw
  have step : -C*B≤Z*Q := by dsimp only [C];linarith only [raw,flat]
  have nf := matching_norm_sq hp h3 W b hb E hE f
  have ng := matching_norm_sq hp h3 W b hb E hE g
  have norm : B≤(1+3005*r)*A := by dsimp only [A,B,r];linarith only [nf,ng]
  have eps := (matching_moments hp h3 W b hb).1
  change |Z-1|≤1500*r at eps
  have LZ : L≤Z := by dsimp only [L];linarith only [(abs_le.mp eps).1]
  have L0 : 0<L := by dsimp only [L,r];linarith only [RowFoldE.inv_sqrt_le hp]
  have Z0 : 0<Z := L0.trans_le LZ
  have Ipos : 0<I0 := by
    have pp : (10:ℝ)^14≤p := by exact_mod_cast hp
    rw [show I0=1-61/(p:ℝ) from rfl,sub_pos,div_lt_iff₀ (by linarith : (0:ℝ)<p)]
    linarith
  have hr : 0≤r := by positivity
  have c0 : 0≤C := by dsimp only [C];positivity
  have a0 : 0≤A := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have step2 : -(C*(1+3005*r)*A)≤Z*Q := by
    have h := mul_le_mul_of_nonneg_left norm c0
    linarith only [h,step]
  have d := div_le_div_of_nonneg_left (show 0≤C*(1+3005*r)*A by positivity) L0 LZ
  have t := (div_le_iff₀ Z0).mpr (show -(C*(1+3005*r)*A)≤Q*Z by linarith only [step2])
  change -(C*(1+3005*r)/L)*A≤Q
  apply le_trans _ t
  convert neg_le_neg d using 1 <;> ring

theorem physical_of_product (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (n : TailNonempty p)
    (b : X p) (he : (nuOf (LayerCycles.E n)).weight b≠0) {a : ℝ} (ha : 0≤a)
    (product : ProductLower hp h3 W (chart p b) (LayerCycles.middle_inj n b he) a) :
    JointBlockLower (nubOf (LayerCycles.E n) b) (matchCov (kernelOf (LayerCycles.E n) (LayerCycles.E n) b))
      (foldCov (nubOf (LayerCycles.E n) b) (foldUnit (LayerCycles.E n) (F n) b)) (physicalPrice p a) := by
  classical
  let E := LayerCycles.E n
  let D := F n
  have h20 : (2:ℝ)^20≤p := by exact_mod_cast (by norm_num : 2^20≤10^14).trans hp
  have hyp := (tail_upperDatumHyp p W h20 n).one0 .L
  have hs : GamSupported E D := hyp.supp
  have hx : ∀ σ : Equiv.Perm (Fin 3),∀ ω,E.weight (ω ∘ σ)=E.weight ω := hyp.exch
  have pos := (OrderedMiddle.reserved hp W n (le_refl _) b he).1
  rw [midDens_eq_ratio _ _ hs he] at pos
  have hf : (nuOf D).weight b≠0 := fun u=>by rw [u,zero_div] at pos;exact (Real.exp_pos _).not_ge pos
  have supports : FlatPair (pair E b) (chart p b) matchSign ∧ FlatPair (pair D b) (chart p b) sign := physical_pair h3 n b he hf
  obtain ⟨pe,pf⟩ := supports
  intro f g
  have H := flat_bound hp h3 W (chart p b) (LayerCycles.middle_inj n b he) ha product _ _ pe pf
    (f ∘ (read p).symm) (g ∘ (read p).symm)
  rw [ReservedFold.fold_cov_eq _ _ hs he hf,ReservedFold.match_cov_eq _ hx he,ReservedFold.match_cov_eq _ hx he]
  simpa only [pair,cov_map,norm_left_map _ _ hx he] using H

theorem selected_of_product (k : Fin 310) (lo : (bandOf k).1≤p) (h3 : p%4=3)
    (W : WeilBound (ZMod p)) (n : TailNonempty p) {a : ℝ} (ha : 0≤a)
    (spectral : ∀ b : Y p,∀ hb : Function.Injective (unc b),
      ProductLower ((RowFoldE.band_prices k).1.trans lo) h3 W b hb a)
    (price : physicalPrice p a ≤ (((entry k).prices false .L).joint:ℝ)*(√(p:ℝ))⁻¹) :
    MiddleRange.JointEstimate p (LayerCycles.E n) (F n) ((entry k).prices false .L) := by
  intro b he f g
  have h := physical_of_product ((RowFoldE.band_prices k).1.trans lo) h3 W n b he ha
    (spectral _ _) f g
  have norm := add_nonneg (sq_nonneg (nrm (nubOf (LayerCycles.E n) b) f)) (sq_nonneg (nrm (nubOf (LayerCycles.E n) b) g))
  exact (mul_le_mul_of_nonneg_right (neg_le_neg price) norm).trans h

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint
