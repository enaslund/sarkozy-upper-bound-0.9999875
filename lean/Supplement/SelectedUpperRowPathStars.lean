module

public import Supplement.SelectedUpperRowPathFeatures

/-! The two pure-star operators and their joint quadratic form under the pinned product reference. -/
@[expose] public section
open scoped BigOperators
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.Path
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.JointRows.StarOps
variable {p : ℕ} [Fact p.Prime]

noncomputable abbrev sk (p : ℕ) [Fact p.Prime] (s : Bool) := Coll.starKer (F:=ZMod p) (sign s)

set_option maxHeartbeats 1000000 in
theorem star_scalar (hp : 10^14≤p) (h3 : p%4=3) (ν : Fin 3→FiniteLaw (ZMod p))
    (hd : ∀ i t,(ν i).weight t≤(cap i:ℝ)^2/(p:ℝ))
    (hm : ∀ i j t,(ν i).weight t≠0 → |mchi (ν j) t|≤100/(p:ℝ))
    (s : Bool) (f g : Y p→ℝ) (hf : (blockLaw ν).expect f=0) (hg : (blockLaw ν).expect g=0) :
    let r := (√(p:ℝ))⁻¹
    |kf (blockLaw ν) (sk p s) f g| ≤ r*scalar s (values ν f) (values ν g)+
      (1/1000)*r*nrm (blockLaw ν) f*nrm (blockLaw ν) g := by
  intro r
  let D := fun i j => (sign s i j:ℝ)
  let T := sets2 (Fin 3)
  have hP : (10:ℝ)^14≤p := by exact_mod_cast hp
  have hβ : 0≤100/(p:ℝ) := by positivity
  have hβ' : 100/(p:ℝ)≤1 := by rw [div_le_iff₀ (by linarith : (0:ℝ)<p)]; linarith
  have hD (i j) : |D i j|≤1 := by rcases signs s i j with h|h|h <;> simp [D,h]
  have hk (i : Fin 3) : (cap i:ℝ)^2≤3 := by unfold cap; split <;> norm_num
  have hmean := meanKernelPrime_bound (by omega : p≠2) ν D T (κ:=3) (by norm_num) hβ hβ' hD
    (fun i t=>(hd i t).trans (div_le_div_of_nonneg_right (hk i) (Nat.cast_nonneg _))) hm f g hf hg
  have hT : T.card=4 := by decide
  have hcoef : (2*3*4*2^3*3:ℝ)*(100/(p:ℝ))≤1/1000 := by
    rw [←mul_div_assoc,div_le_iff₀ (by linarith : (0:ℝ)<p)]; linarith
  have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoef (show 0≤r by dsimp only [r]; positivity)) (FiveType.nrm_nonneg (blockLaw ν) f)) (FiveType.nrm_nonneg (blockLaw ν) g)
  simp only [hT,Fintype.card_fin,Nat.cast_ofNat] at hmean
  rw [show sk p s=starKernel D T from funext fun x=>funext fun y=>starKer_eq_starKernel h3 _ (signs s) x y,
    kf_eq_bform,show (starKernel D T : Y p→Y p→ℝ)=_ from funext fun x=>funext fun y=>starKernel_eq_prime ν D T x y,bform_add]
  apply (abs_add_le ..).trans
  apply add_le_add (pure_scalar h3 ν s f g hf hg)
  apply hmean.trans
  dsimp only [r] at *
  linarith only [h']

set_option maxHeartbeats 1500000 in
theorem product_stars (hp : 10^14≤p) (h3 : p%4=3) (ν : Fin 3→FiniteLaw (ZMod p))
    (hd : ∀ i t,(ν i).weight t≤(cap i:ℝ)^2/(p:ℝ))
    (hm : ∀ i j t,(ν i).weight t≠0 → |mchi (ν j) t|≤100/(p:ℝ)) :
    let μ := blockLaw ν
    let r := (√(p:ℝ))⁻¹
    (∀ s, PerpBound μ (sk p s) (((if s then 4 else 24/5:ℝ)+1/1000)*r)) ∧
    ∀ f g : Y p→ℝ, μ.expect f=0 → μ.expect g=0 →
      |kf μ (sk p false) f f|+|kf μ (sk p false) g g|+2*|kf μ (sk p true) f g| ≤
        (481/100)*r*(nrm μ f^2+nrm μ g^2) := by
  intro μ r
  have hr : 0≤r := by dsimp only [r]; positivity
  have norm (f : Y p→ℝ) (hf : μ.expect f=0) : √(∑ i,values ν f i^2)≤nrm μ f := by
    simpa only [Real.sqrt_sq (FiveType.nrm_nonneg (blockLaw ν) f)] using Real.sqrt_le_sqrt (energy h3 ν hd f hf)
  constructor
  · intro s f g hf hg
    let z : ℝ := if s then 4 else 24/5
    have hz : 0≤z := by dsimp only [z]; split <;> norm_num
    have op : scalar s (values ν f) (values ν g)≤z*√(∑ i,values ν f i^2)*√(∑ i,values ν g i^2) := by
      cases s with
      | false => exact scalar_matching (values ν f) (values ν g)
      | true => exact scalar_fold (values ν f) (values ν g)
    have hn := mul_le_mul (mul_le_mul_of_nonneg_left (norm f hf) hz) (norm g hg)
      (Real.sqrt_nonneg _) (mul_nonneg hz (FiveType.nrm_nonneg μ f))
    have hs := star_scalar hp h3 ν hd hm s f g hf hg
    change |kf μ (sk p s) f g|≤r*scalar s (values ν f) (values ν g)+(1/1000)*r*nrm μ f*nrm μ g at hs
    change _ ≤ (z+1/1000)*r*nrm μ f*nrm μ g
    nlinarith only [hs,mul_le_mul_of_nonneg_left (op.trans hn) hr]
  · intro f g hf hg
    have h1 := star_scalar hp h3 ν hd hm false f f hf hf
    have h2 := star_scalar hp h3 ν hd hm false g g hg hg
    have h3' := star_scalar hp h3 ν hd hm true f g hf hg
    have hs := (scalar_joint (values ν f) (values ν g)).trans (mul_le_mul_of_nonneg_left
      (add_le_add (energy h3 ν hd f hf) (energy h3 ν hd g hg)) (by norm_num))
    dsimp only [μ,r] at *
    nlinarith only [h1,h2,h3',mul_le_mul_of_nonneg_left hs hr,
      mul_nonneg hr (sq_nonneg (nrm (blockLaw ν) f-nrm (blockLaw ν) g)),
      mul_nonneg hr (add_nonneg (sq_nonneg (nrm (blockLaw ν) f)) (sq_nonneg (nrm (blockLaw ν) g)))]

end Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.Path
