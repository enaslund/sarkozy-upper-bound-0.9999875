module

public import Supplement.PhysicalUpperLineDenseLowOldStars
public import Supplement.PhysicalUpperLineDenseHighSigned
import all Supplement.PhysicalUpperLineDenseRebates
import all Supplement.PhysicalUpperLineDenseHighMixture

/-! The individual softened RL channel has a centered full-star price at most
12/√p; its mixture has a single law on the eighteen-site chart. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low
open Finset Sarkozy.Labellings Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralD.StarMatrix
open Sarkozy.PartV Sarkozy.Recentering Sarkozy.Cuts

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private theorem gamma (hp : P3≤p) : 1+((18+(dictionary 2).card-1:ℕ):ℝ)*gramPrice p≤1.001 := by
  let q:ℝ:=(p:ℝ)⁻¹
  have h : (167*2^40:ℝ)≤p := by exact_mod_cast hp
  have p0 : 0<(p:ℝ) := by linarith
  have q0 : 0≤q := by dsimp [q]; positivity
  have qs : q≤0.00000000000000546 := by
    dsimp only [q]; rw [←one_div]; apply (div_le_iff₀ p0).mpr; linarith only [h]
  have rs : √q≤0.000000074 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [qs]⟩
  have G := (envelopes (√q) q 0 (by decide) q0 (by linarith) (Real.sqrt_nonneg _) rs).1
  rw [←frame_price hp] at G
  have sz : 18+(dictionary 2).card=282 := by simpa [isRL] using (dictionary_sizes (2:Fin 3)).1
  rw [sz]
  norm_num
  linarith only [G]

private theorem delta_center (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G (isRL 2))).Nonempty) (f g : (I→ZMod p)→ℝ) :
    let μ:=halfLaw hn
    |High.form μ (mixtureStars (data 2 false)) (center μ f) (center μ g)| ≤
      5.06*rp p*nrm μ f*nrm μ g := by
  let μ:=halfLaw hn
  let c: ((I→ZMod p)→ℝ)→((I→ZMod p)→ℂ):=fun t x=>(t x:ℂ)
  have fc (u : (I→ZMod p)→ℝ) : cent μ.weight (c u)=c (center μ u) := by
    funext x; simp [c,cent,center,muE_ofReal]
  have size (u : (I→ZMod p)→ℝ) : √(∑ x,μ.weight x*‖c u x‖^2)=nrm μ u := by
    rw [show (∑ x,μ.weight x*‖c u x‖^2)=μ.expect (fun x=>u x^2) from real_energy μ u,High.sqrt_energy]
  have eq (K F G) : kernelForm μ μ K F G=High.form μ K F G := (kernelForm_apply ..).trans (High.form_nested ..).symm
  obtain ⟨hs,ha⟩ := full_forms 2 hn hp h3 w (c f) (c g)
  dsimp only [μ] at fc size eq
  simp only [fc,size] at hs ha
  simp only [symBil,skewBil,c,bil_ofReal,Complex.conj_ofReal,
    ←Complex.ofReal_add,←Complex.ofReal_sub,←Complex.ofReal_ofNat,←Complex.ofReal_div,Complex.norm_real,Real.norm_eq_abs,eq] at hs ha
  let K:=mixtureStars (p:=p) (data 2 false)
  let x:=High.form μ K (center μ f) (center μ g)
  let y:=High.form μ K (center μ g) (center μ f)
  let Γ:=1+((18+(dictionary 2).card-1:ℕ):ℝ)*gramPrice p
  change |(x+y)/2| ≤ rp p*(cap 2 false false:ℝ)*Γ*nrm μ f*nrm μ g at hs
  change |(x-y)/2| ≤ rp p*(cap 2 false true:ℝ)*Γ*nrm μ f*nrm μ g at ha
  have prices : (cap 2 false false:ℝ)+(cap 2 false true:ℝ)=5.05 := by norm_num [cap]
  have α := (abs_add_le ((x+y)/2) ((x-y)/2)).trans (add_le_add hs ha)
  rw [show (x+y)/2+(x-y)/2=x by ring] at α
  have C : (cap 2 false false:ℝ)*Γ+(cap 2 false true:ℝ)*Γ≤5.06 := by
    rw [←add_mul,prices]
    linarith only [gamma (p:=p) hp]
  dsimp only
  change |x|≤_
  apply α.trans
  calc _ = ((cap 2 false false:ℝ)*Γ+(cap 2 false true:ℝ)*Γ)*(rp p*nrm μ f*nrm μ g) := by ring
       _ ≤ 5.06*(rp p*nrm μ f*nrm μ g) := mul_le_mul_of_nonneg_right C (by
             unfold rp; exact mul_nonneg (mul_nonneg (by positivity) (nrm_nonneg ..)) (nrm_nonneg ..))
       _ = _ := by ring

theorem rl_star_centered (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G (isRL 2))).Nonempty) (a : Fin 4) (f g : (I→ZMod p)→ℝ)
    (hf : (halfLaw hn).expect f=0) (hg : (halfLaw hn).expect g=0) :
    |High.form (halfLaw hn) (High.star (component 2 a)) f g|≤11.06*rp p*nrm (halfLaw hn) f*nrm (halfLaw hn) g := by
  let μ:=halfLaw hn
  let K:=mixtureStars (p:=p) (data 2 false)
  have mat : ∀ a b : Fin 4, component 2 a=component 2 b := by
    intro j k; funext u v; rfl
  have kernel : K=fun x y=>High.star (component 2 a) x y-High.star (original (isRL 2)) x y := by
    funext x y
    rw [show K x y= _ from High.star_mixture 2 x y]
    have same (b : Fin 4) : High.star (component 2 b) x y=High.star (component 2 a) x y := congrArg (fun M=>High.star M x y) (mat b a)
    rw [show (fun b=>High.star (component 2 b) x y)=(fun _=>High.star (component 2 a) x y) from funext same,FiniteLaw.expect_const]
  have d:=delta_center hp h3 w hn f g
  have cf : center μ f=f := by funext x; simp [center,show μ.expect f=0 from hf]
  have cg : center μ g=g := by funext x; simp [center,show μ.expect g=0 from hg]
  change |High.form μ K (center μ f) (center μ g)|≤_ at d
  rw [cf,cg,kernel,High.form_sub] at d
  have old:=old_star_centered hp h3 w hn f g hf hg
  have all:=(abs_add_le (High.form μ (High.star (component 2 a)) f g-High.form μ (High.star (original (isRL 2))) f g)
    (High.form μ (High.star (original (isRL 2))) f g)).trans (add_le_add d old)
  rw [sub_add_cancel] at all
  exact all.trans_eq (by ring)
end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low
