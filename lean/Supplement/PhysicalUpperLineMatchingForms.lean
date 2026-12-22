module

public import Supplement.PhysicalUpperLineMatchingRotation
public import Supplement.PhysicalUpperLineMatchingDensity

/-! Signed, ordered and total-mass bounds for the actual CL comparison
before restoring its two marginal laws. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.ConstantLine
open Finset Matrix Sarkozy.Cuts Sarkozy.Labellings Sarkozy.Recentering Sarkozy.IndexSupport
open Sarkozy.NormBoundsPaper Sarkozy.PartV Sarkozy.SpectralC
open Nine.Strict (matrixOf)
variable {p : ℕ} [Fact p.Prime]
variable (hn : (injLabellings (ZMod p) G).Nonempty)

private theorem uniform_form (h3 : p%4=3) (f g : Y p→ℝ) :
    kernelForm (u6 p) (u6 p) matchK f g=rotated h3 f g := by
  unfold rotated tensorForm mulVec dotProduct
  rw [kernelForm_apply]
  simp only [FiniteLaw.expect,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [←Equiv.sum_comp (rotTuple p) (fun y=>(u6 p).weight x*(f x*((u6 p).weight y*(matchK x y*g y))))]
  apply sum_congr rfl
  intro y _
  have e (j : ZMod 6) : rotTuple p y (rot j)=y j := congrArg y (rot.symm_apply_apply j)
  simp only [matchK,e,piKron_apply,matrixOf,paleyPair,prod_mul_distrib,uweight,prod_const,card_univ,ZMod.card,u6weight]
  field_simp [Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero]

private theorem actual_form (h3 : p%4=3) (f g : Y p→ℝ) :
    kernelForm (marginal hn) (marginal hn) matchK f g=
      rotated h3 (fun x=>density hn x*f x) (fun y=>density hn y*g y) := by
  rw [←uniform_form,kernelForm_apply,kernelForm_apply]
  rw [←reweight hn (fun x=>f x*(marginal hn).expect (fun y=>matchK x y*g y))]
  apply (u6 p).expect_congr
  intro x
  rw [←reweight hn (fun y=>matchK x y*g y)]
  have e (y) : density hn y*(matchK x y*g y)=matchK x y*(density hn y*g y) := by ring
  simp only [e,mul_assoc]

private theorem norm_density (hp : 2^47≤p) (w : WeilBound (ZMod p)) (f : Y p→ℝ) :
    nrm (u6 p) (fun x=>density hn x*f x)≤(1000236/1000000)*nrm (marginal hn) f := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (nrm_nonneg ..))
  rw [mul_pow,Cuts.nrm_sq_expect,Cuts.nrm_sq_expect,←reweight hn,←FiniteLaw.expect_const_mul]
  apply (u6 p).expect_mono
  intro x
  have d := density_range hn hp w x
  have up : density hn x≤(1000236/1000000:ℝ)^2 := le_trans d.2 (by norm_num)
  nlinarith only [mul_le_mul_of_nonneg_right up (mul_nonneg d.1 (sq_nonneg (f x)))]

private theorem scale (hp : 2^47≤p) (w : WeilBound (ZMod p)) (a : ℝ) (a0 : 0≤a) (f g : Y p→ℝ) :
    a*nrm (u6 p) (fun x=>density hn x*f x)*nrm (u6 p) (fun x=>density hn x*g x)≤
    (1000473/1000000)*a*nrm (marginal hn) f*nrm (marginal hn) g := by
  have h := mul_le_mul (norm_density hn hp w f) (norm_density hn hp w g) (nrm_nonneg ..)
    (mul_nonneg (by norm_num) (nrm_nonneg ..))
  have b := mul_le_mul_of_nonneg_right (by norm_num : (1000236/1000000:ℝ)^2≤1000473/1000000)
    (mul_nonneg (nrm_nonneg (marginal hn) f) (nrm_nonneg (marginal hn) g))
  nlinarith only [mul_le_mul_of_nonneg_left h a0,mul_le_mul_of_nonneg_left b a0]

theorem actual_ordered (hp : 2^47≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (f g : Y p→ℝ) :
    |kernelForm (marginal hn) (marginal hn) matchK f g-(marginal hn).expect f*(marginal hn).expect g|≤
      (1000473/1000000)*rho p*nrm (marginal hn) f*nrm (marginal hn) g := by
  rw [actual_form hn h3]
  have h := rotated_ordered hp h3 (fun x=>density hn x*f x) (fun y=>density hn y*g y)
  rw [reweight,reweight] at h
  exact h.trans (scale hn hp w _ (radii hp).1 f g)

theorem actual_symmetric (hp : 2^47≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (f g : Y p→ℝ) :
    let B := kernelForm (marginal hn) (marginal hn) matchK
    |(B f g+B g f)/2-(marginal hn).expect f*(marginal hn).expect g|≤
      (1000473/1000000)*(√3/2*rho p+2*rp p^2)*nrm (marginal hn) f*nrm (marginal hn) g := by
  intro B
  simp only [B,actual_form hn h3]
  have h := rotated_symmetric hp h3 (fun x=>density hn x*f x) (fun y=>density hn y*g y)
  rw [reweight,reweight] at h
  exact h.trans (scale hn hp w _ (add_nonneg (mul_nonneg (by positivity) (radii hp).1) (by positivity)) f g)

theorem actual_mass (hp : 2^47≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) :
    |kmass (marginal hn) matchK-1|≤13/100000000 := by
  rw [kmass_eq_kernelForm]
  have h := actual_ordered hn hp h3 w (fun _=>1) (fun _=>1)
  simp only [FiniteLaw.expect_const,Cuts.nrm_one,mul_one] at h
  obtain ⟨_,r,_,s,_⟩ := radii hp
  linarith

end Sarkozy.RecordInduction.UpperRepair.ConstantLine
