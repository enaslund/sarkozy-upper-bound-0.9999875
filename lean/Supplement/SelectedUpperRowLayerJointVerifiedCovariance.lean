module

public import Supplement.SelectedUpperRowLayerJointSiteCovariance

/-! Scalar single-site covariance on the observed field labels. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.JointRows.StarOps
  Sarkozy.JointRows.PaleyGauss Sarkozy.Labellings
open LayerCycles (Y M allowed)
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime]

theorem gam_center_field (ν : FiniteLaw (ZMod p)) (t v : ZMod p) :
    gam ν t v=ν.expect (fun a=>chiR p (t-a)*chiR p (v-a))-mchi ν t*mchi ν v := by
  let f := fun a=>chiR p (t-a)
  let g := fun a=>chiR p (v-a)
  have eq : (fun a=>phi ν t a*phi ν v a)=fun a=>f a*g a-f a*ν.expect g-ν.expect f*g a+ν.expect f*ν.expect g := by
    funext a;dsimp only [phi,mchi,f,g];ring
  rw [gam,eq,FiniteLaw.expect_add,FiniteLaw.expect_sub,FiniteLaw.expect_sub,
    FiniteLaw.expect_mul_const,FiniteLaw.expect_const_mul,FiniteLaw.expect_const]
  change _=ν.expect (fun a=>f a*g a)-ν.expect f*ν.expect g
  ring

theorem verified_covariance (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p))
    (b : Y p) (hb : Function.Injective (unc b)) :
    CovarianceBound (coord hp h3 W b hb) (30*(√(p:ℝ))⁻¹) := by
  classical
  let ν := coord hp h3 W b hb
  let r := (√(p:ℝ))⁻¹
  have big : (10:ℝ)^14≤p := by exact_mod_cast hp
  have pp : (0:ℝ)<p := by linarith
  have sqrtpos : 0<√(p:ℝ) := Real.sqrt_pos.mpr pp
  have rr : r*(p:ℝ)=√(p:ℝ) := by
    apply (mul_right_inj' sqrtpos.ne').mp
    dsimp only [r]
    rw [←mul_assoc,mul_inv_cancel₀ sqrtpos.ne',one_mul,Real.mul_self_sqrt pp.le]
  have rs : r≤1/10000000 := RowFoldE.inv_sqrt_le hp
  have hr : 0≤r := by positivity
  intro i t ht v hv diff
  obtain ⟨l,hl⟩ := (mem_filter.mp ht).2
  obtain ⟨k,hk⟩ := (mem_filter.mp hv).2
  have out (s : I) (u : ZMod p) (h : (ν s).weight u≠0) : u∉M b := by
    have inSet : u∈allowed b s.1 s.2 := by by_contra n;exact h (ite_eq_right n)
    exact (mem_filter.mp inSet).2.1
  have z := site_pair_sum h3 W b hb i t v (out l t hl) (out k v hk) diff
  let Q := allowed b i.1 i.2
  have card : (p:ℝ)/8≤(Q.card:ℝ) := by
    have lo := (LayerCycles.allowed_card h3 W b hb i.1 i.2).1
    change (p:ℝ)/8≤((allowed b i.1 i.2).card:ℝ)
    linarith only [lo,big]
  have sumCast : ∑a∈Q,chiR p (t-a)*chiR p (v-a)=((∑a∈Q,ch a t*ch a v:ℤ):ℝ) := by
    push_cast
    apply sum_congr rfl
    intro a _
    have lt : chiR p (t-a)= -(ch a t:ℝ) := by
      change (quadraticChar (ZMod p) (t-a):ℝ)= -(quadraticChar (ZMod p) (a-t):ℝ)
      exact_mod_cast ReservedFold.chi_rev h3 a t
    have lv : chiR p (v-a)= -(ch a v:ℝ) := by
      change (quadraticChar (ZMod p) (v-a):ℝ)= -(quadraticChar (ZMod p) (a-v):ℝ)
      exact_mod_cast ReservedFold.chi_rev h3 a v
    rw [lt,lv];ring
  have expect : |(ν i).expect (fun a=>chiR p (t-a)*chiR p (v-a))|≤21*r := by
    rw [PinCoordinate.expect_unifOn];change |(∑a∈Q,chiR p (t-a)*chiR p (v-a))/(Q.card:ℝ)|≤_
    rw [sumCast,abs_div,abs_of_nonneg (show 0≤(Q.card:ℝ) from Nat.cast_nonneg _),div_le_iff₀ (by linarith : (0:ℝ)<Q.card)]
    have bound := mul_le_mul_of_nonneg_left card hr
    have sqr : 10000000≤√(p:ℝ) := (Real.le_sqrt (by norm_num) pp.le).mpr (by norm_num at big ⊢;exact big)
    change 4*|((∑a∈Q,ch a t*ch a v:ℤ):ℝ)|≤10*√(p:ℝ)+31 at z
    linarith only [bound,z,rr,sqr]
  have m1 := coord_mean hp h3 W b hb l.1 i.1 l.2 i.2 t hl
  have m2 := coord_mean hp h3 W b hb k.1 i.1 k.2 i.2 v hk
  have prod := mul_le_mul m1 m2 (abs_nonneg _) (show 0≤10*r by positivity)
  rw [←abs_mul] at prod
  rw [gam_center_field]
  apply (abs_sub ..).trans
  apply (add_le_add expect prod).trans
  change 21*r+(10*r)*(10*r)≤30*r
  nlinarith only [mul_le_mul_of_nonneg_right rs hr,hr]

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint.Certificate
