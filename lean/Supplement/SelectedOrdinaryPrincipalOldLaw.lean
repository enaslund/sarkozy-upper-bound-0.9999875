module

public import Supplement.SelectedOrdinaryPrincipalTally
public import Supplement.SelectedOrdinaryPrincipalMonomials
public import Supplement.SelectedOrdinaryColumnStrict

/-! The normalized four-pin center density and its old-root polynomial differ by a mean-square price of order 1/p. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Principal
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.JointRows.PaleyGauss Sarkozy.Labellings Sarkozy.ExtractionK

variable {p : ℕ} [Fact p.Prime]
noncomputable abbrev softSite (b : Flat p) (j : I) := Column.value b (false,j)
noncomputable def full (b : Flat p) (T : Finset I) (t : ZMod p) : ℝ :=
  ∑j,(alpha T j:ℝ)*softSite b j t
noncomputable def sumOps (ν : I→FiniteLaw (ZMod p)) (A : Finset I→ZMod p→ℝ) (x : Flat p) : ℝ :=
  ∑T∈supports,wOp ν T (A T) x

theorem old_law_sq (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b) (j : I) :
    let μ:=FiniteLaw.uniform (ZMod p)
    let ν:=Base.sites hp W hb
    let F:=fun t=>(p:ℝ)*(ν j).weight t-softSite b j t
    ip μ F F≤19000/(p:ℝ) := by
  intro μ ν F
  let r:=(√(p:ℝ))⁻¹
  let n:=Marginal.normalizer b j
  let a:=A b j
  have pp : (0:ℝ)<p := Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have rr : r^2=(p:ℝ)⁻¹ := by rw [inv_pow,Real.sq_sqrt pp.le]
  have c0 : 0<(a.card:ℝ) := Nat.cast_pos.mpr (Base.positive hp W hb j).card_pos
  have card : 15*(a.card:ℝ)≤p := by
    have H:=(abs_le.mp (old_counts W hb j)).2
    have big:=Base.sqrt_floor hp
    have sq:=(Real.mul_self_sqrt pp.le)
    have mul:=mul_le_mul_of_nonneg_right big (Real.sqrt_nonneg (p:ℝ))
    change 16*(a.card:ℝ)-p≤_ at H
    nlinarith only [H,mul,sq,big]
  have Wt (t : ZMod p) : (p:ℝ)*(ν j).weight t=if t∈a then 16*n else 0 := by
    change (p:ℝ)*(if t∈a then (a.card:ℝ)⁻¹ else 0)=_
    by_cases h : t∈a
    · simp only [h,ite_true];dsimp only [n,Marginal.normalizer]
      change (p:ℝ)*(a.card:ℝ)⁻¹=16*((p:ℝ)/(16*(a.card:ℝ)));ring
    · simp only [h,ite_false,mul_zero]
  have price : (16*n-16)^2≤230400*r^2 := by
    have e:=pow_le_pow_left₀ (abs_nonneg _) (Marginal.normalizer_dev hp W hb j) 2
    rw [sq_abs] at e
    change (n-1)^2≤(30*r)^2 at e
    nlinarith only [e]
  have point (t : ZMod p) : F t*F t≤(if t∈a then 230400*r^2 else 0)+(if t∈M b then 256 else 0) := by
    dsimp only [F]
    rw [Wt]
    by_cases out : t∈M b
    · have bad : t∉a := fun m=>(mem_filter.mp m).2.1 out
      simp only [bad,out,ite_false,ite_true,zero_sub,neg_mul_neg,zero_add]
      have v:=Column.value_bounds b (false,j) t
      have sq0:=pow_le_pow_left₀ v.1 v.2 2
      exact (show softSite b j t*softSite b j t≤256 by nlinarith only [sq0])
    · simp only [out,ite_false,add_zero,softSite,Column.value_outside hb (false,j) t out]
      by_cases m : t∈a
      · have ma : t∈A b (false,j).2 := m
        simp only [m,ma,ite_true];simpa only [sq] using price
      · have ma : t∉A b (false,j).2 := m
        simp only [m,ma,ite_false,sub_self,zero_mul,le_refl]
  have H:=μ.expect_mono point
  change ip μ F F≤_ at H
  rw [FiniteLaw.expect_add,FiniteLaw.expect_uniform,FiniteLaw.expect_uniform,ZMod.card,←sum_filter,filter_mem_eq_inter,univ_inter,
     ←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at H
  apply H.trans
  apply (le_div_iff₀ pp).mpr
  rw [add_mul,div_mul_cancel₀ _ pp.ne',div_mul_cancel₀ _ pp.ne']
  have sr : (a.card:ℝ)*r^2≤1/15 := by
    rw [rr,←div_eq_mul_inv,div_le_iff₀ pp];linarith only [card]
  have m : ((M b).card:ℝ)≤12 := by exact_mod_cast cap b
  linarith only [sr,m]

theorem old_law_op (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p}
    (hb : Function.Injective b) (T : Finset I) (ne : T.Nonempty) (j : I) :
    let ν:=Base.sites hp W hb
    nrm (blockLaw ν) (wOp ν T (fun t=>(p:ℝ)*(ν j).weight t-softSite b j t))≤570/(p:ℝ) := by
  intro ν
  let F:=fun t=>(p:ℝ)*(ν j).weight t-softSite b j t
  have H:=wOp_norm_le_odd (by omega : p≠2) ν T ne (fun i _ t=>Base.density hp W hb i t) F
  have k0 : 0≤κ*(p:ℝ)⁻¹ := mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg _))
  have Z:=H.trans (mul_le_mul_of_nonneg_left (old_law_sq hp W hb j) k0)
  rw [ip_self_eq] at Z
  apply (sq_le_sq₀ (FiveType.nrm_nonneg ..) (by positivity)).mp
  apply Z.trans
  simp only [div_eq_mul_inv,κ,c]
  nlinarith only [sq_nonneg ((p:ℝ)⁻¹)]

theorem map_sum {Y : Type*} [DecidableEq Y] (ν : I→FiniteLaw (ZMod p)) (T : Finset I) (L : Finset Y) (a : Y→ℝ)
    (f : Y→ZMod p→ℝ) (x : Flat p) :
    wOp ν T (fun t=>∑i∈L,a i*f i t) x=∑i∈L,a i*wOp ν T (f i) x := by
  unfold wOp
  simp only [sum_mul,mul_assoc,StarOps.expect_finset_sum,FiniteLaw.expect_const_mul]

theorem map_sub (ν : I→FiniteLaw (ZMod p)) (T : Finset I) (f g : ZMod p→ℝ) (x : Flat p) :
    wOp ν T f x-wOp ν T g x=wOp ν T (fun t=>f t-g t) x := by
  simp only [wOp,sub_mul,FiniteLaw.expect_sub]

theorem full_norm (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b) :
    let ν:=Base.sites hp W hb
    nrm (blockLaw ν) (fun x=>principal ν x-sumOps ν (full b) x)≤550000/(p:ℝ) := by
  intro ν
  let F:=fun (j : I) t=>(p:ℝ)*(ν j).weight t-softSite b j t
  let fee:=(570:ℝ)/(p:ℝ)
  have eq (x : Flat p) : principal ν x-sumOps ν (full b) x=
       ∑T∈supports,∑j,(alpha T j:ℝ)*wOp ν T (F j) x := by
    change (∑T∈supports,_)-(∑T∈supports,_)=_
    rw [←sum_sub_distrib];apply sum_congr rfl;intro T _
    rw [map_sub,←map_sum];apply congrArg (fun f=>wOp ν T f x);funext t
    simp only [amplitude,full,F,←sum_sub_distrib,mul_sub]
  simp_rw [eq]
  apply (Cuts.nrm_sum_le (blockLaw ν) supports (fun T x=>∑j,(alpha T j:ℝ)*wOp ν T (F j) x)).trans
  have bound (T : Finset I) (m : T∈supports) : nrm (blockLaw ν) (fun x=>∑j,(alpha T j:ℝ)*wOp ν T (F j) x)≤(absMass T:ℝ)*fee := by
    have ne : T.Nonempty := nonempty_iff_ne_empty.mpr (mem_erase.mp m).1
    apply (Cuts.nrm_sum_le (blockLaw ν) univ (fun j x=>(alpha T j:ℝ)*wOp ν T (F j) x)).trans
    simp only [Cuts.nrm_smul]
    change _ ≤ (↑(∑j,|alpha T j|):ℝ)*fee
    simp only [Int.cast_sum,Int.cast_abs,sum_mul]
    apply sum_le_sum;intro j _;exact mul_le_mul_of_nonneg_left (old_law_op hp h3 W hb T ne j) (abs_nonneg _)
  apply (sum_le_sum bound).trans
  rw [←sum_mul]
  have tot : (∑T∈supports,(absMass T:ℝ))≤960 := by exact_mod_cast total_abs
  apply (mul_le_mul_of_nonneg_right tot (show 0≤fee by positivity)).trans
  dsimp only [fee];simp only [div_eq_mul_inv]
  linarith only [inv_nonneg.mpr (Nat.cast_nonneg p : (0:ℝ)≤p)]

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Principal
