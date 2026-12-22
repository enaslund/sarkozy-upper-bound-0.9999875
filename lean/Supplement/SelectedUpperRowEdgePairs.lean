module

public import Supplement.SelectedUpperRowEdgeBias

/-! The exact two-vertex count with and without one directed square condition. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.EdgeBias
open Finset Sarkozy.Labellings Sarkozy.Spectral Sarkozy.PartV
variable {p : ℕ} [Fact p.Prime]

def option (b : Bool) (y z : ZMod p) : Prop :=
  if b then quadraticChar (ZMod p) (z-y)=1 else z≠y
instance (b : Bool) (y z : ZMod p) : Decidable (option b y z) := by unfold option;split <;> infer_instance

def choices (A B : Finset (ZMod p)) (b : Bool) : ℕ := ∑y∈A,(B.filter (option b y)).card

private theorem contribution (y z : ZMod p) :
    2*(if option true y z then (1:ℝ) else 0)-(if option false y z then 1 else 0)=
      ((quadraticChar (ZMod p) (z-y):ℤ):ℝ) := by
  by_cases h : z=y
  · simp [h,option]
  · rcases quadraticChar_dichotomy (sub_ne_zero.mpr h) with q|q <;> norm_num [option,q,h]

private theorem difference (A B : Finset (ZMod p)) :
    2*(choices A B true:ℝ)-choices A B false=
      ∑y∈A,∑z∈B, ((quadraticChar (ZMod p) (z-y):ℤ):ℝ) := by
  have price (s : Bool) : (choices A B s:ℝ)=∑y∈A,∑z∈B,if option s y z then (1:ℝ) else 0 := by
    unfold choices
    simp only [Nat.cast_sum,card_filter,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [price,price,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl;intro y _
  rw [mul_sum,←sum_sub_distrib]
  exact sum_congr rfl fun z _=>contribution y z

private theorem distinct (A B : Finset (ZMod p)) : (A.card:ℝ)*B.card-p≤choices A B false := by
  have one (y : ZMod p) : B.card≤(B.filter (option false y)).card+1 := by
    have e : B.filter (option false y)=B.erase y := by ext z;simp [option,mem_erase,and_comm]
    rw [e]
    by_cases m : y∈B
    · rw [card_erase_of_mem m];have := card_pos.mpr ⟨y,m⟩;omega
    · simp [erase_eq_of_notMem m]
  have h := sum_le_sum (s:=A) (fun y _=>one y)
  simp only [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib] at h
  change A.card*B.card≤choices A B false+A.card at h
  have bound : A.card≤p := (card_le_univ A).trans_eq (ZMod.card p)
  have w : (A.card:ℝ)*B.card ≤ choices A B false+p := by exact_mod_cast (by omega : A.card*B.card ≤ choices A B false+p)
  linarith only [w]

theorem pair_ratio (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (TV : Target.TwoVariable)
    {X : Finset (ZMod p)} {m₀ price : ℕ} (hX : X.card≤ m₀) (hm : m₀≤34) (A B : Cell X)
    (da : A.roots.card≤9) (db : B.roots.card≤9) (cap : price≤20000000)
    (paid : 100*best m₀ A.roots.card B.roots.card≤98*price) :
    let C := (choices A.values B.values false:ℝ)
    let Q := (choices A.values B.values true:ℝ)
    Real.exp (-((price:ℝ)/(p:ℝ)))*C ≤ 2*Q ∧ 2*Q ≤ Real.exp ((price:ℝ)/(p:ℝ))*C := by
  intro C Q
  let m := (2:ℝ)^(A.roots.card+B.roots.card)
  have m0 : 0 < m := by positivity
  have m1 : m≤262144 := (pow_le_pow_right₀ (by norm_num : 1≤(2:ℝ)) (show A.roots.card+B.roots.card≤18 by omega)).trans (by norm_num)
  have a := size hp W (hX.trans hm) A da
  have b := size hp W (hX.trans hm) B db
  have h := mul_le_mul a b (by positivity) (by positivity)
  have ab : (p*(999/1000):ℝ)^2 ≤ m*((A.values.card:ℝ)*B.values.card) := by
    dsimp only [m];rw [pow_add];nlinarith only [h]
  have high : (10:ℝ)^14≤p := by exact_mod_cast hp
  have p0 : (0:ℝ)<p := by linarith
  have mc : ((p:ℝ)^2)*(99/100)≤ m*C := by
    nlinarith only [ab,mul_le_mul_of_nonneg_left (distinct A.values B.values) m0.le,
      mul_le_mul_of_nonneg_right m1 p0.le, mul_le_mul_of_nonneg_right high p0.le]
  have err := either_bias hp h3 W TV hX A B da db
  rw [←difference] at err
  change m*|2*Q-C|≤(best m₀ A.roots.card B.roots.card:ℝ)*p at err
  have pay : 100*(best m₀ A.roots.card B.roots.card:ℝ)≤98*(price:ℝ) := by exact_mod_cast paid
  have q : |2*Q-C|≤((99/100)*(price:ℝ)/p)*C := by
    rw [div_mul_eq_mul_div,le_div_iff₀ p0]
    apply (le_of_mul_le_mul_left (a:=m) _ m0)
    nlinarith only [mul_le_mul_of_nonneg_right mc (Nat.cast_nonneg (α:=ℝ) price),
      mul_le_mul_of_nonneg_right pay (sq_nonneg (p:ℝ)),mul_le_mul_of_nonneg_right err p0.le,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) price) (sq_nonneg (p:ℝ))]
  have hq := abs_le.mp q
  have c0 : 0≤C := Nat.cast_nonneg _
  have q0 : 0≤Q := Nat.cast_nonneg _
  have e : 1+(price:ℝ)/(p:ℝ)≤Real.exp ((price:ℝ)/(p:ℝ)) := by linarith only [Real.add_one_le_exp ((price:ℝ)/(p:ℝ))]
  have r : (99/100)*(price:ℝ)/p≤(price:ℝ)/p := div_le_div_of_nonneg_right
    (by linarith only [Nat.cast_nonneg (α:=ℝ) price]) p0.le
  constructor
  · rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
    have lower : C ≤ (1+(price:ℝ)/(p:ℝ))*(2*Q) := by
      have hs : (price:ℝ)/p≤1/100 := (div_le_iff₀ p0).mpr
        (by linarith only [high,show (price:ℝ)≤20000000 by exact_mod_cast cap])
      have one : ((99/100)*(price:ℝ)/p)*(1+(price:ℝ)/p)≤(price:ℝ)/p := by
        rw [mul_div_assoc]
        nlinarith only [mul_le_mul_of_nonneg_right hs (show 0≤(price:ℝ)/p by positivity),
          show 0≤(price:ℝ)/p by positivity]
      nlinarith only [mul_le_mul_of_nonneg_left hq.1 (show (0:ℝ)≤1+(price:ℝ)/p by positivity),mul_le_mul_of_nonneg_right one c0]
    exact lower.trans (mul_le_mul_of_nonneg_right e (by positivity))
  · linarith only [hq.2,mul_le_mul_of_nonneg_right r c0,mul_le_mul_of_nonneg_right e c0]

end Sarkozy.RecordInduction.UpperPrime.JointRows.EdgeBias
