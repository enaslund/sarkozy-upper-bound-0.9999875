module

public import Supplement.SelectedOrdinarySingleData

/-! Every single-graph pivot has squared price 42 times its absolute mass.
The first moment is at most 1300 times that mass divided by p. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Single
open Finset Sarkozy.Target Sarkozy.SecondOrder Marginal

theorem second_price {r γ q l : ℝ} (r0 : 0≤r) (r1 : r≤1/10^7) (g1 : γ≤100001/100000)
    (q0 : 0≤q) (q1 : q≤12*l) (l0 : 0≤l) (l1 : l≤3072) :
    γ*r^2*(q+2^4*6000*r*l^2)≤r^2*(42*l) := by
  have ll := mul_le_mul_of_nonneg_left l1 l0
  have ll' : l^2≤l*3072 := by simpa only [sq] using ll
  have err := mul_le_mul r1 ll' (sq_nonneg _) (by norm_num)
  have fine : q+2^4*6000*r*l^2≤(83/2)*l := by linarith only [q1,err,l0]
  have total := mul_le_mul g1 fine (add_nonneg q0 (by positivity)) (by norm_num)
  rw [show γ*r^2*(q+2^4*6000*r*l^2)=r^2*(γ*(q+2^4*6000*r*l^2)) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith only [total,l0]) (sq_nonneg r)

theorem first_price {ι : Type*} [Fintype ι] (a : ι→ℝ) (s : ι→ℕ) (sizes : ∀i,2≤ s i ∧ s i≤9)
    {r γ : ℝ} (r0 : 0≤r) (r1 : r≤1/10^7) (g1 : γ≤100001/100000)
    {n : ℕ} (en : n≤23) :
    γ*(r^2*2^4*(pivV a s + ((4:ℕ):ℝ)/2*pivU a s+
      r*(pivX a s+(((4:ℕ):ℝ)/2+n)*pivW a s)))≤(1300*pivL a)*r^2 := by
  obtain ⟨u,v,w,x⟩:=small_ranks a s (fun i=>(sizes i).2)
  have n0 : (n:ℝ)≤23 := by exact_mod_cast en
  have pay := mul_le_mul (show ((4:ℕ):ℝ)/2+n≤25 by push_cast;linarith only [n0]) w (pivW_nonneg ..) (by norm_num)
  let Z := pivV a s+((4:ℕ):ℝ)/2*pivU a s+r*(pivX a s+(((4:ℕ):ℝ)/2+n)*pivW a s)
  have c0 : 0≤pivL a := pivL_nonneg a
  have a0 : 0 ≤ pivX a s+(((4:ℕ):ℝ)/2+n)*pivW a s := add_nonneg (pivX_nonneg ..)
    (mul_nonneg (add_nonneg (by norm_num) (Nat.cast_nonneg _)) (pivW_nonneg ..))
  have hi : pivX a s+(((4:ℕ):ℝ)/2+n)*pivW a s≤306*pivL a := by linarith only [x,pay]
  have h := mul_le_mul r1 hi a0 (by norm_num)
  have z : Z≤81*pivL a := by dsimp only [Z];norm_num only [Nat.cast_ofNat];linarith only [v,u,h,c0]
  have z0 : 0≤Z := add_nonneg (add_nonneg (pivV_nonneg a (fun i=>by have := (sizes i).1;omega))
    (mul_nonneg (by norm_num) (pivU_nonneg ..))) (mul_nonneg r0 a0)
  have total := mul_le_mul g1 z z0 (by norm_num)
  change γ*(r^2*2^4*Z)≤_
  rw [show γ*(r^2*2^4*Z)=r^2*(16*(γ*Z)) by ring,mul_comm (1300*pivL a)]
  exact mul_le_mul_of_nonneg_left (by linarith only [total,c0]) (sq_nonneg r)

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Single
