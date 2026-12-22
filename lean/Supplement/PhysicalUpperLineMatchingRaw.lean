module

public import Supplement.PhysicalUpperLineMatchingForms

/-! The normalized physical CL pair has relative marginal errors at most
0.000471 and bounded density relative to its own two marginals. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.ConstantLine
open Finset Sarkozy.Cuts Sarkozy.Labellings Sarkozy.Recentering Sarkozy.IndexSupport
open Sarkozy.NormBoundsPaper Sarkozy.PartV Sarkozy.SpectralC Sarkozy.F7Repair Nine.Soft.Stars.Insertion
variable {p : ℕ} [Fact p.Prime]
variable (hn : (injLabellings (ZMod p) G).Nonempty) (hp : 2^47≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
noncomputable abbrev mass := kmass (marginal hn) matchK

include hp h3 w in
theorem mass_pos : 0 < mass hn := by
  have h := (abs_le.mp (actual_mass hn hp h3 w)).1
  linarith

noncomputable def rawPair : FiniteLaw (Y p × Y p) where
  weight z := (marginal hn).weight z.1*((marginal hn).weight z.2*matchK z.1 z.2)/mass hn
  nonneg z := div_nonneg (mul_nonneg ((marginal hn).nonneg _) (mul_nonneg ((marginal hn).nonneg _) (match_nonneg ..)))
    (mass_pos hn hp h3 w).le
  total := by
    rw [Fintype.sum_prod_type]
    simp only [←sum_div,←mul_sum]
    exact div_self (mass_pos hn hp h3 w).ne'

local notation "m" => marginal hn
local notation "ν" => rawPair hn hp h3 w

theorem raw_left (x : Y p) : mX ν x=(m).weight x*((m).expect (matchK x)/mass hn) := by
  change (∑ y,(m).weight x*((m).weight y*matchK x y)/mass hn)=_
  rw [←sum_div,←mul_sum,mul_div_assoc];rfl

theorem raw_right (y : Y p) : mY ν y=(m).weight y*((m).expect (fun x=>matchK x y)/mass hn) := by
  change (∑ x,(m).weight x*((m).weight y*matchK x y)/mass hn)=_
  have eq (x) : (m).weight x*((m).weight y*matchK x y)=(m).weight y*((m).weight x*matchK x y) := by ring
  simp only [eq]
  rw [←sum_div,←mul_sum,mul_div_assoc];rfl

private theorem deficit {z r a : ℝ} (hz : |z-1|≤13/100000000) (hr : 999539/1000000≤r ∧ r≤100047/100000)
    (ha : 0≤a) : |a-a*(r/z)|≤(471/1000000)*(a*(r/z)) := by
  obtain ⟨zl,zu⟩ := abs_le.mp hz
  have z0 : 0<z := by linarith
  have e : |1-r/z|≤(471/1000000)*(r/z) := by
    apply abs_le.mpr
    constructor <;> field_simp [z0] <;> linarith [hr.1,hr.2]
  rw [←mul_one_sub,abs_mul,abs_of_nonneg ha,mul_left_comm]
  exact mul_le_mul_of_nonneg_left e ha

theorem raw_deficit (x : Y p) :
    |(m).weight x-mX ν x|≤(471/1000000)*mX ν x ∧ |(m).weight x-mY ν x|≤(471/1000000)*mY ν x := by
  rw [raw_left,raw_right]
  have a := actual_marginals hn hp h3 w x
  exact ⟨deficit (actual_mass hn hp h3 w) a.1 ((m).nonneg x),deficit (actual_mass hn hp h3 w) a.2 ((m).nonneg x)⟩

theorem raw_sup (x y : Y p) : (ν).weight (x,y)≤9^2*mX ν x*mY ν y := by
  rw [raw_left,raw_right]
  change (m).weight x*((m).weight y*matchK x y)/mass hn≤_
  have zx := actual_marginals hn hp h3 w x
  have zy := actual_marginals hn hp h3 w y
  have z0 := mass_pos hn hp h3 w
  have zm := (abs_le.mp (actual_mass hn hp h3 w)).2
  have prod := mul_le_mul zx.1.1 zy.2.1 (by norm_num) (le_trans (by norm_num) zx.1.1)
  have small : matchK x y * mass hn ≤ 9^2*(m).expect (matchK x)*(m).expect (fun t=>matchK t y) := by
    have c := mul_le_mul_of_nonneg_right (match_cap hp x y) z0.le
    linarith only [c,zm,prod]
  have e := mul_le_mul_of_nonneg_left small (mul_nonneg ((m).nonneg x) ((m).nonneg y))
  field_simp [z0.ne']
  nlinarith only [e]

theorem raw_form (f g : Y p→ℝ) : form ν f g=kernelForm m m matchK f g/mass hn := by
  change (∑ z : Y p×Y p,((m).weight z.1*((m).weight z.2*matchK z.1 z.2)/mass hn)*(f z.1*g z.2))=_
  rw [Fintype.sum_prod_type]
  simp only [kernelForm,LinearMap.mk₂_apply,sum_div]
  exact sum_congr rfl fun x _=>sum_congr rfl fun y _=>by ring

theorem raw_ordered (f g : Y p→ℝ) :
    |form ν f g-(m).expect f*(m).expect g/mass hn|≤(10005/10000)*rp p*nrm m f*nrm m g := by
  rw [raw_form,←sub_div,abs_div,abs_of_pos (mass_pos hn hp h3 w)]
  apply (div_le_iff₀ (mass_pos hn hp h3 w)).mpr
  have e := actual_ordered hn hp h3 w f g
  obtain ⟨_,radius,h0,_,_⟩ := radii hp
  have z := (abs_le.mp (actual_mass hn hp h3 w)).1
  have c : 1000473/1000000*rho p≤(10005/10000)*rp p*mass hn := by
    have h := mul_le_mul_of_nonneg_left (show 1-13/100000000≤ mass hn by linarith) h0
    linarith only [radius,h,h0]
  exact e.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c (nrm_nonneg ..)) (nrm_nonneg ..)).trans_eq (by ring))

theorem raw_symmetric (f g : Y p→ℝ) (hf : (m).expect f=0) :
    |(form ν f g+form ν g f)/2|≤(86647/100000)*rp p*nrm m f*nrm m g := by
  rw [raw_form,raw_form,←add_div,div_right_comm,abs_div,abs_of_pos (mass_pos hn hp h3 w)]
  apply (div_le_iff₀ (mass_pos hn hp h3 w)).mpr
  have e := actual_symmetric hn hp h3 w f g
  dsimp only at e
  rw [hf,zero_mul,sub_zero] at e
  obtain ⟨rr,radius,h0,small,_⟩ := radii hp
  have sqrt3 : Real.sqrt 3≤173206/100000 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  have z := (abs_le.mp (actual_mass hn hp h3 w)).1
  have c : 1000473/1000000*(√3/2*rho p+2*rp p^2)≤(86647/100000)*rp p*mass hn := by
    have h := mul_le_mul_of_nonneg_left (show 1-13/100000000≤ mass hn by linarith) h0
    nlinarith only [radius,h,mul_le_mul_of_nonneg_right sqrt3 rr,mul_le_mul_of_nonneg_left small h0,h0]
  exact e.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c (nrm_nonneg ..)) (nrm_nonneg ..)).trans_eq (by ring))

end Sarkozy.RecordInduction.UpperRepair.ConstantLine
