module

public import Supplement.SelectedUpperRowTwinJointFeatures
public import Supplement.SelectedUpperRowTwinFoldRemainders

/-! Bound both matching stars and the coupled star quadratic form on the product
law of the six pinned sites. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.Joint
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings Sarkozy.JointRows
  Sarkozy.JointRows.StarOps Sarkozy.JointRows.PaleyGauss Sarkozy.Peyre Sarkozy.ExtractionK
open LayerFold (Flat)
variable {p : ℕ} [Fact p.Prime]

noncomputable abbrev sk (p : ℕ) [Fact p.Prime] (s : Bool) := Coll.starKer (F:=ZMod p) (matrix s)

theorem star_scalar (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p}
    (hb : Function.Injective b) (s : Bool) (f g : Flat p→ℝ)
    (hf : (blockLaw (sites hp W hb)).expect f=0) (hg : (blockLaw (sites hp W hb)).expect g=0) :
    let ν := sites hp W hb
    let r := (√(p:ℝ))⁻¹
    |kf (blockLaw ν) (sk p s) f g|≤r*scalar s (values ν f) (values ν g)+
      (18/100)*r*nrm (blockLaw ν) f*nrm (blockLaw ν) g := by
  intro ν r
  let D := fun i j=>(matrix s i j:ℝ)
  have hs (i j : Fin 6) : |D i j|≤1 := by rcases signs s i j with e|e|e <;> simp [D,e]
  have M := meanKernelPrime_bound (by omega : p≠2) ν D Fold.J (by norm_num : 0≤(4001/1000:ℝ))
    (by norm_num : (0:ℝ)≤1/1000000) (by norm_num) hs (density hp W hb) (means hp W hb) f g hf hg
  have nJ : Fold.J.card=57 := by decide
  simp only [Fintype.card_fin,nJ,Nat.cast_ofNat] at M
  rw [show sk p s=starKernel D Fold.J from funext fun x=>funext fun y=>starKer_eq_starKernel h3 _ (signs s) x y,
    kf_eq_bform,show (starKernel D Fold.J : Flat p→Flat p→ℝ)=_ from funext fun x=>funext fun y=>starKernel_eq_prime ν D Fold.J x y,bform_add]
  apply (abs_add_le ..).trans
  apply add_le_add (pure_scalar h3 ν s f g hf hg)
  apply M.trans
  have t := mul_nonneg (show 0≤r by positivity) (mul_nonneg (FiveType.nrm_nonneg (blockLaw ν) f) (FiveType.nrm_nonneg (blockLaw ν) g))
  change 2*6*57*2^6*(4001/1000)*r*(1/1000000)*nrm (blockLaw ν) f*nrm (blockLaw ν) g ≤ _
  linarith only [t]

set_option maxHeartbeats 700000 in
theorem product_stars (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b) :
    let ν := sites hp W hb
    let μ := blockLaw ν
    let r := (√(p:ℝ))⁻¹
    PerpBound μ (sk p false) (23*r) ∧
    ∀ f g : Flat p→ℝ, μ.expect f=0 → μ.expect g=0 →
      |kf μ (sk p false) f f|+|kf μ (sk p false) g g|+2*|kf μ (sk p true) f g|≤
        (2295/100)*r*(nrm μ f^2+nrm μ g^2) := by
  intro ν μ r
  have hr : 0≤r := by positivity
  have norm (f : Flat p→ℝ) (hf : μ.expect f=0) : √(∑i,values ν f i^2)≤Fold.c*nrm μ f := by
    have h := Real.sqrt_le_sqrt (energy hp h3 W hb f hf)
    rwa [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by norm_num [Fold.c]),Real.sqrt_sq (FiveType.nrm_nonneg _ _)] at h
  constructor
  · intro f g hf hg
    have H := star_scalar hp h3 W hb false f g hf hg
    have q := scalar_matching (values ν f) (values ν g)
    have Q := mul_le_mul (mul_le_mul_of_nonneg_left (norm f hf) (by norm_num : (0:ℝ)≤45/2)) (norm g hg) (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num) (mul_nonneg (by norm_num [Fold.c]) (FiveType.nrm_nonneg _ _)))
    have total := mul_nonneg hr (mul_nonneg (FiveType.nrm_nonneg μ f) (FiveType.nrm_nonneg μ g))
    change |kf μ (sk p false) f g| ≤ r*scalar false (values ν f) (values ν g)+18/100*r*nrm μ f*nrm μ g at H
    have ag := mul_le_mul_of_nonneg_left (q.trans Q) hr
    dsimp only [Fold.c] at ag
    linarith only [ag,H,total]
  · intro f g hf hg
    have h1 := star_scalar hp h3 W hb false f f hf hf
    have h2 := star_scalar hp h3 W hb false g g hg hg
    have h3' := star_scalar hp h3 W hb true f g hf hg
    have hs := (scalar_joint (values ν f) (values ν g)).trans (mul_le_mul_of_nonneg_left
      (add_le_add (energy hp h3 W hb f hf) (energy hp h3 W hb g hg)) (by norm_num))
    have ps := mul_le_mul_of_nonneg_left hs hr
    dsimp only [ν,μ,r,Fold.c] at *
    nlinarith only [h1,h2,h3',ps,
      mul_nonneg hr (sq_nonneg (nrm (blockLaw (sites hp W hb)) f-nrm (blockLaw (sites hp W hb)) g)),
      mul_nonneg hr (add_nonneg (sq_nonneg (nrm (blockLaw (sites hp W hb)) f)) (sq_nonneg (nrm (blockLaw (sites hp W hb)) g)))]

end Sarkozy.RecordInduction.UpperPrime.JointRows.Twin.Joint
