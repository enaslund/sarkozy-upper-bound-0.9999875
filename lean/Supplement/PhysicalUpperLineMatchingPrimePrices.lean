module

public import Supplement.PhysicalUpperLineMatchingCorrection
public import Supplement.PhysicalUpperLineMatchingOld

/-! The two CL comparisons at one prime, including the cost of restoring
both exact marginals and of subtracting the original symmetric form. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.ConstantLine
open Finset Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.F7Repair Sarkozy.Cuts Sarkozy.SpectralC
open Sarkozy.Recentering Sarkozy.Extraction Nine.Soft.Stars.Insertion
variable {p : ℕ} [Fact p.Prime] (hn : (injLabellings (ZMod p) G).Nonempty)
variable (hp : 2^47≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
local notation "μ" => marginal hn
local notation "ν" => rawPair hn hp h3 w
noncomputable abbrev repl := corrected hn hp h3 w (correction hn hp h3 w)

theorem new_both (f : Y p→ℝ) :
    (repl hn hp h3 w).expect (fun z=>f z.1)=(μ).expect f ∧ (repl hn hp h3 w).expect (fun z=>f z.2)=(μ).expect f := by
  let D := correction hn hp h3 w
  let P := repl hn hp h3 w
  exact ⟨(expect_fst P f).trans (congrArg (fun M=>FiniteLaw.expect M f) (law_ext D.left : margX P=μ)),
         (expect_snd P f).trans (congrArg (fun M=>FiniteLaw.expect M f) (law_ext D.right : margY P=μ))⟩

theorem new_error (f g : Y p→ℝ) (hf : (μ).expect f=0) (hg : (μ).expect g=0) :
    |form (repl hn hp h3 w) f g-form ν f g|≤(189/100000)*rp p*nrm μ f*nrm μ g := by
  let D := correction hn hp h3 w
  let F := fun x=>D.a x*f x
  let H := fun y=>D.b y*g y
  have split : form (repl hn hp h3 w) f g-form ν f g=form ν F g+form ν f H := by
    change (∑z : Y p×Y p,(ν).weight z*(1+D.a z.1+D.b z.2)*(f z.1*g z.2))-
      (∑z : Y p×Y p,(ν).weight z*(f z.1*g z.2))=
      (∑z : Y p×Y p,(ν).weight z*(F z.1*g z.2))+(∑z : Y p×Y p,(ν).weight z*(f z.1*H z.2))
    rw [←sum_sub_distrib,←sum_add_distrib]
    exact sum_congr rfl fun _ _=>by dsimp only [F,H];ring
  rw [split]
  have a := raw_ordered hn hp h3 w F g
  have b := raw_ordered hn hp h3 w f H
  rw [hg,mul_zero,zero_div,sub_zero] at a
  rw [hf,zero_mul,zero_div,sub_zero] at b
  have r0 := (radii hp).2.2.1
  have nf := nrm_mul_le μ D.a f (by norm_num) D.small_a
  have ng := nrm_mul_le μ D.b g (by norm_num) D.small_b
  have a' := mul_le_mul_of_nonneg_right nf (mul_nonneg r0 (nrm_nonneg μ g))
  have b' := mul_le_mul_of_nonneg_right ng (mul_nonneg r0 (nrm_nonneg μ f))
  have pos := mul_nonneg (mul_nonneg r0 (nrm_nonneg μ f)) (nrm_nonneg μ g)
  change nrm μ F*_≤_ at a'
  change nrm μ H*_≤_ at b'
  apply (abs_add_le ..).trans
  nlinarith only [a,b,a',b',pos]

theorem new_ordered (f g : Y p→ℝ) (hf : (μ).expect f=0) (hg : (μ).expect g=0) :
    |form (repl hn hp h3 w) f g|≤(10024/10000)*rp p*nrm μ f*nrm μ g := by
  have e := new_error hn hp h3 w f g hf hg
  have b := raw_ordered hn hp h3 w f g
  rw [hf,zero_mul,zero_div,sub_zero] at b
  have pos := mul_nonneg (mul_nonneg (radii hp).2.2.1 (nrm_nonneg μ f)) (nrm_nonneg μ g)
  have t := abs_add_le (form (repl hn hp h3 w) f g-form ν f g) (form ν f g)
  rw [sub_add_cancel] at t
  nlinarith only [t,e,b,pos]

theorem new_norm (f g : Y p→ℝ) (hf : (μ).expect f=0) (hg : (μ).expect g=0) :
    |form (repl hn hp h3 w) f g|≤2*rp p*nrm μ f*nrm μ g := by
  have pos := mul_nonneg (mul_nonneg (radii hp).2.2.1 (nrm_nonneg μ f)) (nrm_nonneg μ g)
  nlinarith only [new_ordered hn hp h3 w f g hf hg,pos]

def price (skew : Bool) : ℚ := if skew then 10028/10000 else 9486/10000

theorem change_prime (he : (injLabellings (ZMod p) LineConstant.G).Nonempty) (four : FourCycleBound p)
    (f g : Y p→ℝ) (hf : (μ).expect f=0) (hg : (μ).expect g=0) (skew : Bool) :
    let a := form (repl hn hp h3 w) f g
    let b := form (repl hn hp h3 w) g f
    let o := form (orig hn) f g
    |(1/2)*a+(if skew then -(1/2) else 1/2)*b-(if skew then 0 else 1)*o| ≤
      (price skew:ℝ)*rp p*nrm μ f*nrm μ g := by
  have pos := mul_nonneg (mul_nonneg (radii hp).2.2.1 (nrm_nonneg μ f)) (nrm_nonneg μ g)
  cases skew
  · have a := abs_le.mp (new_error hn hp h3 w f g hf hg)
    have b := abs_le.mp (new_error hn hp h3 w g f hg hf)
    have S := abs_le.mp (raw_symmetric hn hp h3 w f g hf)
    have O := abs_le.mp (old_centered hn he hp h3 w four f g hf hg)
    simp only [Bool.false_eq_true,ite_false,one_mul,price,Rat.cast_div,Rat.cast_ofNat]
    apply abs_le.mpr
    constructor <;> nlinarith only [a.1,a.2,b.1,b.2,S.1,S.2,O.1,O.2,pos]
  · have a := abs_le.mp (new_ordered hn hp h3 w f g hf hg)
    have b := abs_le.mp (new_ordered hn hp h3 w g f hg hf)
    simp only [ite_true,zero_mul,sub_zero,price,Rat.cast_div,Rat.cast_ofNat]
    apply abs_le.mpr
    constructor <;> nlinarith only [a.1,a.2,b.1,b.2,pos]

end Sarkozy.RecordInduction.UpperRepair.ConstantLine
