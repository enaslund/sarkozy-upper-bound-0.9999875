module

public import Supplement.SelectedOrdinaryColumnData

/-! A single physical column has squared pivot price at most 2.1 times its absolute coefficient mass. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Column
open Finset Sarkozy.Target Sarkozy.SecondOrder Marginal

private theorem rank_error {r U V W X L : ℝ} (_r0 : 0≤r) (r1 : r≤1/10^7)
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

theorem second_price {ι : Type*} [Fintype ι] (a : ι→ℝ) (s : ι→ℕ) (sizes : ∀i,2≤ s i ∧ s i≤9)
    {r γ l : ℝ} (r0 : 0≤r) (r1 : r≤1/10^7) (g1 : γ≤100001/100000)
    (q1 : pivA a≤l) (eq : pivL a=l) (l1 : l≤512) :
    γ*(r^2*pivA a+r^3*pivE r 4 a s)≤r^2*((21/10)*l) := by
  have l0 := pivL_nonneg a
  obtain ⟨u,v,w,x⟩:=small_ranks a s (fun i=>(sizes i).2)
  have err := rank_error r0 r1 (pivU_nonneg a s) (pivV_nonneg a (fun i=>by have := (sizes i).1;omega))
    (pivW_nonneg a s) (pivX_nonneg a s) l0 u v w x
  change pivE r 4 a s≤19500*(pivL a)^2 at err
  have E : 0≤pivE r 4 a s := pivE_nonneg r0 4 a (fun i=>by have := (sizes i).1;omega)
  have q0 := pivA_nonneg a
  rw [eq] at err l0
  have ll : l^2≤512*l := by simpa only [sq] using (mul_le_mul_of_nonneg_right l1 l0)
  have emax : pivE r 4 a s≤10000000*l := by linarith only [ll,err,l0]
  have e := mul_le_mul r1 emax E (by norm_num)
  have h : pivA a+r*pivE r 4 a s≤2*l := by linarith only [e,q1]
  have total := mul_le_mul g1 h (add_nonneg q0 (mul_nonneg r0 E)) (by norm_num)
  rw [show γ*(r^2*pivA a+r^3*pivE r 4 a s)=r^2*(γ*(pivA a+r*pivE r 4 a s)) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith only [total,l0]) (sq_nonneg r)

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Column
