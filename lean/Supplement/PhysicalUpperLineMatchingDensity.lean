module

public import Supplement.PhysicalUpperLineMatchingPermutation

/-! Bounds for each row and column of the six-edge weight against the
actual CL marginal, including the mass of repeated coordinates. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.ConstantLine
open Finset Sarkozy.NormBoundsPaper Sarkozy.PartV Sarkozy.Labellings Sarkozy.Recentering
variable {p : ℕ} [Fact p.Prime]
noncomputable def matchK (x y : Y p) : ℝ := (p:ℝ)^6*∏ j,kP p (y (rot j)-x j)

theorem match_nonneg (x y : Y p) : 0 ≤ matchK x y :=
  mul_nonneg (by positivity) (prod_nonneg fun _ _=>kp0 _)

theorem match_cap (hp : 2^47≤p) (x y : Y p) : matchK x y≤65 := by
  have hq : (2:ℝ)^47≤p := by exact_mod_cast hp
  have h (d : ZMod p) : kP p d≤(2001/1000)/(p:ℝ) := by
    unfold kP
    split
    · exact (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)
    · positivity
  unfold matchK
  have e := prod_le_prod₀ (s:=univ) (fun (j : ZMod 6) _=>kp0 (y (rot j)-x j)) (fun j _=>h (y (rot j)-x j))
  rw [prod_const,card_univ,ZMod.card] at e
  apply (mul_le_mul_of_nonneg_left e (by positivity)).trans
  rw [div_pow,←mul_div_assoc,mul_div_cancel_left₀ _ (pow_ne_zero _ (by positivity : (p:ℝ)≠0))]
  norm_num

theorem match_markov (h3 : p%4=3) (z : Y p) :
    (u6 p).expect (matchK z)=1 ∧ (u6 p).expect (fun x=>matchK x z)=1 := by
  have cancel (a : ℝ) : (1/(p:ℝ))^6*((p:ℝ)^6*a)=a := by field_simp [Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero]
  simp only [FiniteLaw.expect,u6weight,matchK,cancel]
  constructor
  · let L := fun (x : Y p)=>∏ j,kP p (x j-z j)
    have eq : (∑ x,L ((rotTuple p).symm x))=∑ x,L x := Equiv.sum_comp (rotTuple p).symm L
    change (∑ x,L ((rotTuple p).symm x))=1
    rw [eq]
    unfold L
    rw [←Fintype.prod_sum (fun j t=>kP p (t-z j))]
    simp only [NormBoundsPaper2.sum_shift,sum_kP (by omega : p≠2),prod_const_one]
  · rw [←Fintype.prod_sum (fun j x=>kP p (z (rot j)-x))]
    simp only [NormBoundsPaper2.sum_shift',sum_kP (by omega : p≠2),prod_const_one]

variable (hn : (injLabellings (ZMod p) G).Nonempty)
theorem reweight (f : Y p→ℝ) : (u6 p).expect (fun x=>density hn x*f x)=(marginal hn).expect f := by
  unfold FiniteLaw.expect
  apply sum_congr rfl
  intro x _
  rw [u6weight]
  unfold density
  field_simp [Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero]

theorem density_range (hp : 2^47≤p) (w : WeilBound (ZMod p)) (x : Y p) :
    0≤density hn x ∧ density hn x≤100047/100000 := by
  by_cases hi : Function.Injective x
  · have b := density_bounds hn hp w x hi
    exact ⟨le_trans (by norm_num) b.1,b.2⟩
  · simp only [density,off hn x hi,mul_zero]
    norm_num

open Classical in
private theorem repeats (hp : 2^47≤p) :
    (u6 p).expect (fun x=>if Function.Injective x then (0:ℝ) else 1)≤1/100000000000 := by
  have lower := Nat.pow_sub_le_descFactorial p 6
  rw [show p+1-6=p-5 by omega] at lower
  have low : ((p:ℝ)-5)^6 ≤ ((injectives p).card:ℝ) := by
    rw [count]
    simpa only [Nat.cast_pow,Nat.cast_sub (show 5≤p by omega),Nat.cast_ofNat] using (Nat.cast_le (α:=ℝ)).mpr lower
  have hq : (2:ℝ)^47≤p := by exact_mod_cast hp
  have h := pow_le_pow_left₀ (by positivity : 0≤(999999999999/1000000000000)*(p:ℝ))
    (by linarith : (999999999999/1000000000000)*(p:ℝ)≤(p:ℝ)-5) 6
  rw [mul_pow] at h
  have good : ((injectives p).card:ℝ)/(p:ℝ)^6≥1-1/100000000000 :=
    (le_div_iff₀ (by positivity)).mpr ((mul_le_mul_of_nonneg_right (by norm_num) (by positivity)).trans (h.trans low))
  have eq : (u6 p).expect (fun x=>if Function.Injective x then (1:ℝ) else 0)=((injectives p).card:ℝ)/(p:ℝ)^6 := by
    rw [FiniteLaw.expect_uniform]
    simp [injectives,ZMod.card]
  have add := (u6 p).expect_add (fun x=>if Function.Injective x then (0:ℝ) else 1)
    (fun x=>if Function.Injective x then (1:ℝ) else 0)
  have one (x : Y p) : (if Function.Injective x then (0:ℝ) else 1)+(if Function.Injective x then 1 else 0)=1 := by
    split <;> norm_num
  rw [(u6 p).expect_congr one,FiniteLaw.expect_const,eq] at add
  linarith

private theorem row_bounds (hp : 2^47≤p) (w : WeilBound (ZMod p)) (K : Y p→ℝ)
    (K0 : ∀x,0≤K x) (K1 : ∀x,K x≤65) (mass : (u6 p).expect K=1) :
    999539/1000000≤(marginal hn).expect K ∧ (marginal hn).expect K≤100047/100000 := by
  classical
  rw [←reweight]
  have up := (u6 p).expect_mono (g:=fun x=>(100047/100000)*K x)
    fun x=>mul_le_mul_of_nonneg_right (density_range hn hp w x).2 (K0 x)
  rw [FiniteLaw.expect_const_mul,mass,mul_one] at up
  refine ⟨?_,up⟩
  let bad := fun x : Y p=>if Function.Injective x then (0:ℝ) else 1
  have pt (x : Y p) : (99954/100000)*K x-65*bad x≤density hn x*K x := by
    by_cases hi : Function.Injective x
    · simp only [bad,hi,ite_true,mul_zero,sub_zero]
      exact mul_le_mul_of_nonneg_right (density_bounds hn hp w x hi).1 (K0 x)
    · simp only [bad,hi,ite_false,mul_one,density,off hn x hi,mul_zero,zero_mul]
      linarith [K1 x]
  have lo := (u6 p).expect_mono pt
  simp only [FiniteLaw.expect_sub,FiniteLaw.expect_const_mul,mass,mul_one] at lo
  have b : (u6 p).expect bad≤1/100000000000 := repeats hp
  linarith

theorem actual_marginals (hp : 2^47≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (z : Y p) :
    (999539/1000000≤(marginal hn).expect (matchK z) ∧ (marginal hn).expect (matchK z)≤100047/100000) ∧
    (999539/1000000≤(marginal hn).expect (fun x=>matchK x z) ∧ (marginal hn).expect (fun x=>matchK x z)≤100047/100000) :=
  ⟨row_bounds hn hp w _ (match_nonneg z) (match_cap hp z) (match_markov h3 z).1,
   row_bounds hn hp w _ (fun x=>match_nonneg x z) (fun x=>match_cap hp x z) (match_markov h3 z).2⟩

end Sarkozy.RecordInduction.UpperRepair.ConstantLine
