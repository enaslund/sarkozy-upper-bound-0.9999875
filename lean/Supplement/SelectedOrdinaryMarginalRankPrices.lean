module

public import Supplement.SelectedOrdinaryMarginalMomentPrices
public import Supplement.SelectedOrdinaryMarginalPrime

/-! Degree-sensitive H5 estimates retain the ranks of the moving trace root sets. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Marginal
open Finset Sarkozy.Target Sarkozy.SecondOrder

theorem small_ranks {ι : Type*} [Fintype ι] (a : ι→ℝ) (s : ι→ℕ) (cap : ∀i,s i≤9) :
    pivU a s≤8*pivL a ∧ pivV a s≤64*pivL a ∧ pivW a s≤9*pivL a ∧ pivX a s≤81*pivL a := by
  have g (i : ι) : (gam (s i):ℝ)≤8 := by exact_mod_cast (show gam (s i)≤8 by unfold gam;have := cap i;omega)
  have sr (i : ι) : (s i:ℝ)≤9 := by exact_mod_cast cap i
  have common {f : ι→ℝ} {k : ℝ} (h : ∀i,f i≤k) : (∑i,|a i| *f i)≤k*pivL a := by
    rw [mul_comm,pivL,sum_mul]
    exact sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (h i) (abs_nonneg _))
  refine ⟨common g,?_,common sr,common (fun i=>(pow_le_pow_left₀ (Nat.cast_nonneg _) (sr i) 2).trans_eq (by norm_num))⟩
  unfold pivV
  simp_rw [mul_assoc]
  exact common (fun i=>(mul_le_mul (show (s i:ℝ)-1≤8 by linarith only [sr i]) (g i)
    (Nat.cast_nonneg _) (by norm_num)).trans_eq (by norm_num))

private theorem rank_error {r U V W X L : ℝ} (_r0 : 0≤r) (r1 : r≤1/10^12)
    (U0 : 0≤U) (V0 : 0≤V) (W0 : 0≤W) (X0 : 0≤X) (L0 : 0≤L)
    (u : U≤8*L) (v : V≤64*L) (w : W≤9*L) (x : X≤81*L) :
    2^4*(2*U*V+(4/2+1)*U^2+L^2+r*(2*W*X+4/2*W^2))≤19500*L^2 := by
  have uv := mul_le_mul u v V0 (by positivity)
  have uu := pow_le_pow_left₀ U0 u 2
  have wx := mul_le_mul w x X0 (by positivity)
  have ww := pow_le_pow_left₀ W0 w 2
  have H : 2*W*X+4/2*W^2≤1620*L^2 := by nlinarith only [wx,ww]
  have last := mul_le_mul r1 H (by positivity) (by norm_num)
  nlinarith only [uv,uu,last,sq_nonneg L]

theorem rank_second {ι : Type*} [Fintype ι] (a : ι→ℝ) (s : ι→ℕ) (sizes : ∀i,2≤ s i ∧ s i≤9)
    {r γ q : ℝ} (r0 : 0≤r) (r1 : r≤1/10^12) (g1 : γ≤1000000001/1000000000)
    (q0 : 0≤q) (sq : pivA a=q) (ls : pivL a≤q) (lc : pivL a≤3584) :
    γ*(r^2*pivA a+r^3*pivE r 4 a s)≤r^2*((1000071/1000000)*q) := by
  obtain ⟨u,v,w,x⟩:=small_ranks a s (fun i=>(sizes i).2)
  have E := rank_error r0 r1 (pivU_nonneg a s) (pivV_nonneg a (fun i=>by have := (sizes i).1;omega))
    (pivW_nonneg a s) (pivX_nonneg a s) (pivL_nonneg a) u v w x
  change pivE r 4 a s≤19500*(pivL a)^2 at E
  have L := mul_le_mul ls lc (pivL_nonneg a) q0
  have cap : pivE r 4 a s≤19500*(q*3584) := by nlinarith only [E,L]
  have re := mul_le_mul r1 cap (pivE_nonneg r0 4 a (fun i=>by have := (sizes i).1;omega)) (by norm_num)
  have HQ : q+r*pivE r 4 a s≤(1000070/1000000)*q := by linarith only [re,q0]
  have total := mul_le_mul g1 HQ (add_nonneg q0 (mul_nonneg r0 (pivE_nonneg r0 4 a (fun i=>by have := (sizes i).1;omega)))) (by norm_num)
  rw [sq,show γ*(r^2*q+r^3*pivE r 4 a s)=r^2*(γ*(q+r*pivE r 4 a s)) by ring]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg r)
  linarith only [total,q0]

theorem rank_first {ι : Type*} [Fintype ι] (a : ι→ℝ) (s : ι→ℕ) (sizes : ∀i,2≤ s i ∧ s i≤9)
    {r γ : ℝ} (r0 : 0≤r) (r1 : r≤1/10^12) (g1 : γ≤1000000001/1000000000) (lc : pivL a≤3584)
    {n : ℕ} (en : n≤23) :
    γ*(r^2*2^4*(pivV a s + ((4:ℕ):ℝ)/2*pivU a s+
      r*(pivX a s+(((4:ℕ):ℝ)/2+n)*pivW a s)))≤5000000*r^2 := by
  obtain ⟨u,v,w,x⟩:=small_ranks a s (fun i=>(sizes i).2)
  have n0 : (n:ℝ)≤23 := by exact_mod_cast en
  have pay := mul_le_mul (show ((4:ℕ):ℝ)/2+n≤25 by push_cast;linarith only [n0]) w (pivW_nonneg ..) (by norm_num)
  let Z := pivV a s+((4:ℕ):ℝ)/2*pivU a s+r*(pivX a s+(((4:ℕ):ℝ)/2+n)*pivW a s)
  have a0 : 0 ≤ pivX a s+(((4:ℕ):ℝ)/2+n)*pivW a s := add_nonneg (pivX_nonneg ..)
    (mul_nonneg (add_nonneg (by norm_num) (Nat.cast_nonneg _)) (pivW_nonneg ..))
  have hi : pivX a s+(((4:ℕ):ℝ)/2+n)*pivW a s≤1100000 := by linarith only [x,pay,lc]
  have h := mul_le_mul r1 hi a0 (by norm_num)
  have z : Z≤290000 := by dsimp only [Z];norm_num only [Nat.cast_ofNat];linarith only [v,u,h,lc]
  have z0 : 0≤Z := add_nonneg (add_nonneg (pivV_nonneg a (fun i=>by have := (sizes i).1;omega))
    (mul_nonneg (by norm_num) (pivU_nonneg ..))) (mul_nonneg r0 a0)
  have total := mul_le_mul g1 z z0 (by norm_num)
  change γ*(r^2*2^4*Z)≤_
  rw [show γ*(r^2*2^4*Z)=r^2*(16*(γ*Z)) by ring,mul_comm (5000000:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith only [total]) (sq_nonneg r)

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Marginal
