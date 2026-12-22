module

public import Supplement.SelectedOrdinaryJointProduct

/-! Transfer the coupled star form to the strict injective law using the same
isometry for both test functions. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Joint
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.JointRows
  Sarkozy.JointRows.StarOps Sarkozy.JointRows.PaleyGauss Sarkozy.Peyre Sarkozy.ExtractionK
variable {p : ℕ} [Fact p.Prime]

theorem strict_stars_base (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (moving : Target.MovingRoot)
    {b : Flat p} (hb : Function.Injective b) (f g : Flat p→ℝ) (hf : (Base.law hp W hb).expect f=0) (hg : (Base.law hp W hb).expect g=0) :
    let η := Base.law hp W hb
    let r := (√(p:ℝ))⁻¹
    (-(166*r)*(nrm η f^2+nrm η g^2)≤kf η (sk p false) f f+kf η (sk p false) g g+2*kf η (sk p true) f g) := by
  intro η r
  classical
  let ν := Base.sites hp W hb
  let lam := blockLaw ν
  have prob : 1-1/1000000≤prob lam Function.Injective := by
    have h := Base.strict_mass hp W hb
    rw [show (10:ℝ)^6=1000000 by norm_num] at h
    exact h
  have q : 0<Peyre.prob lam Function.Injective := (by norm_num : (0:ℝ)<1-1/1000000).trans_le prob
  have eq : Base.law hp W hb=Peyre.condLaw lam Function.Injective q := by
    apply FiniteLaw.ext
    intro x
    rw [show (Peyre.condLaw lam Function.Injective q).weight x=_ from Coll.strict_product_weight (A b) (Base.positive hp W hb) q x]
    change (if x∈S b then ((S b).card:ℝ)⁻¹ else 0)=_
    rw [show S b=Coll.strictSet (A b) from strict ..]

  let P := Peyre.prob lam Function.Injective
  let U := Cuts.iota lam Function.Injective
  have hm (f : Flat p→ℝ) (hf : η.expect f=0) : lam.expect (U f)=0 := by
    change lam.expect (Cuts.iota lam Function.Injective f)=0
    rw [Cuts.expect_iota lam Function.Injective q,←eq,hf,mul_zero]
  have hN (f : Flat p→ℝ) : nrm lam (U f)=nrm η f := by
    change _=nrm (Base.law hp W hb) f
    rw [eq]; exact Cuts.nrm_iota lam Function.Injective q f
  have hk (s : Bool) (f g : Flat p→ℝ) : kf η (sk p s) f g=kf lam (sk p s) (U f) (U g)/P := by
    change kf (Base.law hp W hb) _ _ _=_
    rw [eq,Restrict.kf_eq_kernelForm,Cuts.kernelForm_cond,Real.sqrt_mul_self q.le,←Restrict.kf_eq_kernelForm]
  have joint := product_stars_base hp h3 W moving hb (U f) (U g) (hm f hf) (hm g hg)
  change -((1658/10)*r)*(nrm lam (U f)^2+nrm lam (U g)^2)≤_ at joint
  rw [hN,hN] at joint
  rw [hk,hk,hk,←add_div,←mul_div_assoc,←add_div,le_div_iff₀ q]
  apply le_trans _ joint
  have H : 1658/10≤166*P := by dsimp only [P];linarith only [prob]
  have nn := mul_nonneg (show 0≤r by positivity) (add_nonneg (sq_nonneg (nrm η f)) (sq_nonneg (nrm η g)))
  linarith only [mul_le_mul_of_nonneg_right H nn]

theorem strict_stars (hp : cutoff≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (moving : Target.MovingRoot)
    {b : Flat p} (hb : Function.Injective b) (f g : Flat p→ℝ) (hf : (law hp W hb).expect f=0) (hg : (law hp W hb).expect g=0) :
    let η := law hp W hb
    let r := (√(p:ℝ))⁻¹
    (-(166*r)*(nrm η f^2+nrm η g^2)≤kf η (sk p false) f f+kf η (sk p false) g g+2*kf η (sk p true) f g) := by

  exact strict_stars_base (small hp) h3 W moving hb f g hf hg

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Joint
