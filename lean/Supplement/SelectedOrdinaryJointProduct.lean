module

public import Supplement.SelectedOrdinaryBaseStarMean
public import Supplement.SelectedOrdinaryJointPure
public import Supplement.SelectedOrdinaryJointChartError

/-! The lower bound on the two diagonal matching forms and the folded cross
term is applied to the same masked feature decomposition on both sides. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Joint
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.JointRows Sarkozy.JointRows.StarOps
variable {p : ℕ} [Fact p.Prime]

theorem mean_error_with (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p}
    (hb : Function.Injective b) (d : Bool) (m : ℝ)
    (budget : 24*3^(Base.degree d)*κ*(46*(√(p:ℝ))⁻¹)≤ m) (f g : Flat p→ℝ)
    (hf : (blockLaw (Base.sites hp W hb)).expect f=0) (hg : (blockLaw (Base.sites hp W hb)).expect g=0) :
    let ν := Base.sites hp W hb
    let μ := blockLaw ν
    let r := (√(p:ℝ))⁻¹
    |kf μ (sk p d) f g-r*c^2*form d (featU ν κ f) (armCoord ν (Mask.region b) f)
      (featU ν κ g) (armCoord ν (Mask.region b) g)|≤ m*r*nrm μ f*nrm μ g := by
  intro ν μ r
  have M := Base.mean_kernel hp W hb d f g hf hg
  have K : (sk p d : Flat p→Flat p→ℝ)=starKernel (coeff d) J := funext fun x=>funext fun y=>
    starKer_eq_starKernel h3 (matrix d) (signs d) x y
  rw [K,kf_eq_bform,show (starKernel (coeff d) J : Flat p→Flat p→ℝ)=_ from
    funext fun x=>funext fun y=>starKernel_eq_prime ν (coeff d) J x y,bform_add,
    masked_pure_base hp W hb d f g hf hg,add_sub_cancel_left]
  apply M.trans
  have m := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right budget (show 0≤r by positivity))
    (FiveType.nrm_nonneg μ f)) (FiveType.nrm_nonneg μ g)
  linarith only [m]

theorem mean_error (hp : cutoff≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p}
    (hb : Function.Injective b) (d : Bool) (f g : Flat p→ℝ)
    (hf : (blockLaw (sites hp W hb)).expect f=0) (hg : (blockLaw (sites hp W hb)).expect g=0) :
    let ν := sites hp W hb
    let μ := blockLaw ν
    let r := (√(p:ℝ))⁻¹
    |kf μ (sk p d) f g-r*c^2*form d (featU ν κ f) (armCoord ν (Mask.region b) f)
      (featU ν κ g) (armCoord ν (Mask.region b) g)|≤1/100*r*nrm μ f*nrm μ g := by

  apply mean_error_with (small hp) h3 W hb d (1/100) _ f g hf hg
  cases d <;> norm_num only [Base.degree,κ,c,Bool.false_eq_true,ite_false,ite_true] <;> linarith only [rate hp]

theorem product_stars_with (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (moving : Target.MovingRoot)
    {b : Flat p} (hb : Function.Injective b) (mE mF P : ℝ) (mf0 : 0≤ mF)
    (be : 24*3^(Base.degree false)*κ*(46*(√(p:ℝ))⁻¹)≤ mE)
    (bf : 24*3^(Base.degree true)*κ*(46*(√(p:ℝ))⁻¹)≤ mF) (paid : 164*c^2+mE+mF≤ P) (f g : Flat p→ℝ)
    (hf : (blockLaw (Base.sites hp W hb)).expect f=0) (hg : (blockLaw (Base.sites hp W hb)).expect g=0) :
    let μ := blockLaw (Base.sites hp W hb)
    let r := (√(p:ℝ))⁻¹
    (-(P*r)*(nrm μ f^2+nrm μ g^2)≤kf μ (sk p false) f f+kf μ (sk p false) g g+2*kf μ (sk p true) f g) := by
  intro μ r
  let ν := Base.sites hp W hb
  let u := featU ν κ f
  let v := featU ν κ g
  let U := armCoord ν (Mask.region b) f
  let V := armCoord ν (Mask.region b) g
  have common := common_of_sites (fun i t=>(ν i).weight t) u v
    (fun t i j ne=>by
      by_cases h : (ν i).weight t=0
      · rw [h,zero_mul]
      · rw [Base.disjoint_sites hp h3 W hb i j ne t h,mul_zero])
    (fun t i no=>⟨feature_zero _ _ _ _ _ no,feature_zero _ _ _ _ _ no⟩)
  have H := scalar h3 u v U V common
  have a : vectorNrm univ u^2+vectorNrm J U^2≤nrm μ f^2 := energy_base hp h3 W moving hb f hf
  have b' : vectorNrm univ v^2+vectorNrm J V^2≤nrm μ g^2 := energy_base hp h3 W moving hb g hg
  have joint : -164*(nrm μ f^2+nrm μ g^2) ≤ form false u U u U+form false v V v V+2*form true u U v V := by
    linarith only [a,b',H]
  have hr : 0≤r := by positivity
  have scaled := mul_le_mul_of_nonneg_left joint (mul_nonneg hr (sq_nonneg c))
  have f1 := (abs_le.mp (mean_error_with hp h3 W hb false mE be f f hf hf)).1
  have g1 := (abs_le.mp (mean_error_with hp h3 W hb false mE be g g hg hg)).1
  have fg := (abs_le.mp (mean_error_with hp h3 W hb true mF bf f g hf hg)).1
  change -(mE*r*nrm μ f*nrm μ f)≤kf μ (sk p false) f f-r*c^2*form false u U u U at f1
  change -(mE*r*nrm μ g*nrm μ g)≤kf μ (sk p false) g g-r*c^2*form false v V v V at g1
  change -(mF*r*nrm μ f*nrm μ g)≤kf μ (sk p true) f g-r*c^2*form true u U v V at fg
  have ss := mul_le_mul_of_nonneg_right paid (mul_nonneg hr (add_nonneg (sq_nonneg (nrm μ f)) (sq_nonneg (nrm μ g))))
  nlinarith only [f1,g1,fg,scaled,ss,mul_nonneg (mul_nonneg mf0 hr) (sq_nonneg (nrm μ f-nrm μ g))]

theorem product_stars_base (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (moving : Target.MovingRoot)
    {b : Flat p} (hb : Function.Injective b) (f g : Flat p→ℝ)
    (hf : (blockLaw (Base.sites hp W hb)).expect f=0) (hg : (blockLaw (Base.sites hp W hb)).expect g=0) :
    let μ := blockLaw (Base.sites hp W hb)
    let r := (√(p:ℝ))⁻¹
    (-((1658/10)*r)*(nrm μ f^2+nrm μ g^2)≤kf μ (sk p false) f f+kf μ (sk p false) g g+2*kf μ (sk p true) f g) := by

  apply product_stars_with hp h3 W moving hb (15/100) (13/10) (1658/10) (by norm_num) _ _ (by norm_num [c]) f g hf hg
  all_goals norm_num only [Base.degree,κ,c,Bool.false_eq_true,ite_false,ite_true];linarith only [Base.rate hp]

theorem product_stars (hp : cutoff≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (moving : Target.MovingRoot)
    {b : Flat p} (hb : Function.Injective b) (f g : Flat p→ℝ)
    (hf : (blockLaw (sites hp W hb)).expect f=0) (hg : (blockLaw (sites hp W hb)).expect g=0) :
    let μ := blockLaw (sites hp W hb)
    let r := (√(p:ℝ))⁻¹
    (-(165*r)*(nrm μ f^2+nrm μ g^2)≤kf μ (sk p false) f f+kf μ (sk p false) g g+2*kf μ (sk p true) f g) := by

  apply product_stars_with (small hp) h3 W moving hb (1/100) (1/100) 165 (by norm_num) _ _ (by norm_num [c]) f g hf hg
  all_goals norm_num only [Base.degree,κ,c,Bool.false_eq_true,ite_false,ite_true];linarith only [rate hp]

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Joint
