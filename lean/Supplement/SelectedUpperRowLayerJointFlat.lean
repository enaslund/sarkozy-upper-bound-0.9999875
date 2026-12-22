module

public import Supplement.SelectedUpperRowLayerJointRemainders
public import Supplement.SelectedUpperRowLayerJointMoments
public import Supplement.SelectedUpperRowLayerJointChart

/-! On the common strict pin law, all pair-law terms except the signed star
quadratic form cost at most 13,365,000 / p. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.ExtractionK
  Sarkozy.JointRows Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperRecords
open LayerCycles (Y)
open ReservedFold (cov)
variable {p : ℕ} [Fact p.Prime]
variable (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (hb : Function.Injective (unc b))

theorem flat_error (h4 : Sarkozy.Extraction.FourCycleBound p) (E F : FiniteLaw (Flat p×Flat p))
    (hE : FlatPair E b matchSign) (hF : FlatPair F b sign) (f g : Flat p→ℝ) :
    let μ := flatRef hp h3 W b hb
    let Z := RowsA.mass μ (Coll.rawKer matchSign)
    let r := (√(p:ℝ))⁻¹
    RowsA.stForm μ (Coll.starKer matchSign) (Coll.starKer sign) (cen μ f) (cen μ g) -
      13365000*r^2*(nrm μ f^2+nrm μ g^2) ≤ Z*(cov E f f+2*cov F f g+cov E g g) := by
  intro μ Z r
  let ZE := RowsA.mass μ (Coll.rawKer matchSign)
  let ZF := RowsA.mass μ (Coll.rawKer sign)
  let star := fun (s : Exterior.Sign) (u v : Flat p→ℝ)=>kf μ (Coll.starKer s) (cen μ u) (cen μ v)
  have me := matching_moments hp h3 W b hb
  have mf := first_moments hp h3 W b hb
  have ene := matching_nonstar hp W h4 _ (middle_card b) _ (pin_signs b) (pin_mem b) (pin_count b) μ
    (flat_weight hp h3 W b hb)
  have eco := matching_collision hp W _ (middle_card b) _ (pin_signs b) (pin_mem b) (pin_count b) μ
    (flat_weight hp h3 W b hb)
  have fne := Extraction.nonstar hp W h4 _ (middle_card b) _ (pin_signs b) (pin_mem b) (pin_count b) μ
    (flat_weight hp h3 W b hb)
  have fco := Extraction.collision hp W _ (middle_card b) _ (pin_signs b) (pin_mem b) (pin_count b) μ
    (flat_weight hp h3 W b hb)
  obtain ⟨qe,qe0,qe'⟩ := scaled hp h3 W b hb matchSign (by decide +kernel) E hE
  obtain ⟨qf,qf0,qf'⟩ := scaled hp h3 W b hb sign (by decide +kernel) F hF
  have eform (u : Flat p→ℝ) : |ZE*cov E u u - star matchSign u u|≤2399776*r^2*nrm μ u*nrm μ u := by
    have h := chart_error hp μ matchSign ene eco me u u
    rw [covariance_chart μ matchSign E qe0 qe'] at h
    norm_num only [Nat.cast_ofNat, Nat.reduceAdd, OfNat.ofNat] at h
    exact h
  have fform : |ZF*cov F f g - star sign f g|≤10915360*r^2*nrm μ f*nrm μ g := by
    have h := chart_error hp μ sign fne fco mf f g
    rw [covariance_chart μ sign F qf0 qf'] at h
    convert h using 1
    ring
  have flo := fold_covariance hp h3 W b hb h4 F hF f g
  change |cov F f g|≤(83/5*r)*nrm μ f*nrm μ g at flo
  have devE := me.1
  have devF := mf.1
  change |ZE-1|≤1500*r at devE
  change |ZF-1|≤1500*r at devF
  have delta : |ZE-ZF|≤3000*r :=
    (abs_sub_le (a:=ZE) 1 ZF).trans (by rw [abs_sub_comm 1];linarith only [devE,devF])
  have correction := mul_le_mul delta flo (abs_nonneg _) (by dsimp only [r];positivity)
  rw [←abs_mul] at correction
  have absorb := mul_le_mul_of_nonneg_left (sq_nonneg (nrm μ f-nrm μ g)) (show 0≤10965160*r^2 by positivity)
  have slack := mul_nonneg (sq_nonneg r) (add_nonneg (sq_nonneg (nrm μ f)) (sq_nonneg (nrm μ g)))
  change star matchSign f f+2*star sign f g+star matchSign g g - _ ≤ ZE*_
  nlinarith only [(abs_le.mp (eform f)).1,(abs_le.mp (eform g)).1,(abs_le.mp fform).1,
    (abs_le.mp correction).1,absorb,slack]

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint
