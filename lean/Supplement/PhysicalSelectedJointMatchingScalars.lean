module

public import Sarkozy.OpsVariance.AlignedRes

/-! Pricing the two aligned matching orientations as one finite class. An
imbalance in the total coefficients is charged against the absolute energy
bound and vanishes when the two totals agree. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Finset

variable {T : Type}

/-- Total credit weight in either orientation of a class. -/
noncomputable def matchingClassWeight (W : Finset T) (side : T → Bool) (w : T → ℝ) (b : Bool) :=
  ∑ t∈W,if side t=b then w t else 0

/-- The upper price after taking both signed and restored alternatives on
the same class. Here P is the lower bound on the sum of the old energies. -/
noncomputable def matchingClassPrice (W : Finset T) (side : T → Bool) (w base debt guard : T → ℝ) (P A : ℝ) :=
  let a := matchingClassWeight W side w true
  let b := matchingClassWeight W side w false
  min (∑ t∈W,guard t) ((∑ t∈W,base t) -
    max 0 (((a+b)/2)*P-|a-b| *A-(∑ t∈W,debt t)))

private theorem orientation_balance {u v x y M : ℝ} (hx : |x|≤M) (hy : |y|≤M) :
    (u+v)/2*(x+y) ≤ u*x+v*y+|u-v| *M := by
  have hxy : |x-y| ≤ 2*M := (abs_sub x y).trans (by linarith only [hx,hy])
  have h := (neg_le_abs ((u-v)*(x-y))).trans_eq (abs_mul ..)
  have hh := h.trans (mul_le_mul_of_nonneg_left hxy (abs_nonneg (u-v)))
  linarith only [hh]

/-- A class-wide bound for arbitrary real matching energies. The error is
linear in the number of actual words with a scale-independent weight cap. -/
theorem matchingClassPrice_bound (W : Finset T) (side : T → Bool) (w base debt guard loss : T → ℝ)
    (x y P A e d cap : ℝ) (he : 0≤e) (hd : 0≤d) (hc : 0≤cap)
    (hx : |x|≤A+e) (hy : |y|≤A+e) (hP : P≤x+y+d*e)
    (hw : ∀ t∈W,0≤w t ∧ w t≤cap)
    (hguard : ∀ t∈W,loss t≤guard t)
    (hbase : ∀ t∈W,loss t≤base t)
    (hcredit : ∀ t∈W,loss t≤base t+debt t-w t*(if side t then x else y)) :
    (∑ t∈W,loss t) ≤ matchingClassPrice W side w base debt guard P A+
      (W.card:ℝ)*cap*(d+1)*e := by
  classical
  let a := matchingClassWeight W side w true
  let b := matchingClassWeight W side w false
  let k := (a+b)/2
  let K := (W.card:ℝ)*cap
  have ha : 0≤a := sum_nonneg fun t ht => by split_ifs <;> first | exact (hw t ht).1 | exact le_rfl
  have hb : 0≤b := sum_nonneg fun t ht => by split_ifs <;> first | exact (hw t ht).1 | exact le_rfl
  have sumw : a+b=∑ t∈W,w t := by
    dsimp only [a,b,matchingClassWeight]; rw [←sum_add_distrib]
    exact sum_congr rfl fun t _ => by cases side t <;> simp
  have hab : a+b≤K := by
    rw [sumw]
    exact (sum_le_sum fun t ht => (hw t ht).2).trans_eq (by simp [K])
  have hk : 0≤k := by dsimp only [k];linarith only [ha,hb]
  have hkK : k≤K := by dsimp only [k];linarith only [ha,hb,hab]
  have hiK : |a-b|≤K := abs_le.mpr ⟨by linarith only [ha,hb,hab],by linarith only [ha,hb,hab]⟩
  have hK : 0≤K := mul_nonneg (Nat.cast_nonneg _) hc
  have herror : k*d*e+|a-b| *e≤K*(d+1)*e := by
    rw [←add_mul,mul_add K]
    apply mul_le_mul_of_nonneg_right _ he
    simpa only [mul_one] using add_le_add (mul_le_mul_of_nonneg_right hkK hd) hiK
  have positiveError : 0≤K*(d+1)*e := mul_nonneg (mul_nonneg hK (by linarith only [hd])) he
  have cond := orientation_balance (u:=a) (v:=b) hx hy
  have pair := mul_le_mul_of_nonneg_left hP hk
  have price : k*P-|a-b| *A ≤ a*x+b*y+K*(d+1)*e := by
    change k*(x+y)≤a*x+b*y+|a-b| *(A+e) at cond
    linarith only [cond,pair,herror]
  have actual : ∑ t∈W,w t*(if side t then x else y)=a*x+b*y := by
    dsimp only [a,b,matchingClassWeight]
    rw [sum_mul,sum_mul,←sum_add_distrib]
    exact sum_congr rfl fun t _ => by cases side t <;> simp
  have hwgt := sum_le_sum hcredit
  rw [sum_sub_distrib,sum_add_distrib,actual] at hwgt
  have hb0 := sum_le_sum hbase
  have hp : (∑ t∈W,loss t) ≤ (∑ t∈W,base t)-max 0 (k*P-|a-b| *A-(∑ t∈W,debt t))+K*(d+1)*e := by
    by_cases hn : k*P-|a-b| *A-(∑ t∈W,debt t)≤0
    · rw [max_eq_left hn,sub_zero]
      exact hb0.trans (le_add_of_nonneg_right positiveError)
    · rw [max_eq_right (le_of_not_ge hn)]
      linarith only [hwgt,price]
  change (∑ t∈W,loss t) ≤ min _ _+K*(d+1)*e
  rw [←min_add_add_right]
  exact le_min ((sum_le_sum hguard).trans (le_add_of_nonneg_right positiveError)) hp

end Sarkozy.RecordInduction.Selected.Repair
