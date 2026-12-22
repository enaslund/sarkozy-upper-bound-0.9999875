module

public import Supplement.PhysicalSelectedJointMatchingScalars

/-! A disjoint exterior bonus uses the smaller total raw weight of the two
orientations, since each exterior energy is nonnegative. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Finset
variable {T : Type}

/-- The native matching class price with a separately established positive
exterior bonus. The signed class price is still available as an alternative. -/
noncomputable def matchingClassExteriorPrice (W : Finset T) (side : T → Bool)
    (w γ base debt guard : T → ℝ) (P A H : ℝ) :=
  let a := matchingClassWeight W side w true
  let b := matchingClassWeight W side w false
  let r := min (matchingClassWeight W side γ true) (matchingClassWeight W side γ false)
  min (∑ t∈W,guard t) ((∑ t∈W,base t)-
    max 0 (((a+b)/2)*P-|a-b| *A+r*H-(∑ t∈W,debt t)))

private theorem positive_coeff {u v x y E ε K : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : u ≤ K) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : E ≤ x+y+ε) (hε : 0 ≤ ε) : min u v*E ≤ u*x+v*y+K*ε := by
  have hm := le_min hu hv
  have he' := mul_le_mul_of_nonneg_left he hm
  have hx' := mul_le_mul_of_nonneg_right (min_le_left u v) hx
  have hy' := mul_le_mul_of_nonneg_right (min_le_right u v) hy
  have hK := mul_le_mul_of_nonneg_right ((min_le_left u v).trans hb) hε
  linarith only [he',hx',hy',hK]

private theorem debit_shift {g b p q ε : ℝ} (he : 0 ≤ ε) (h : p ≤ q+ε) :
    min g (b-max 0 q) ≤ min g (b-max 0 p)+ε := by
  have hm : max 0 p ≤ max 0 q+ε := max_le (add_nonneg (le_max_left ..) he)
    (h.trans (add_le_add (le_max_right ..) le_rfl))
  rw [←min_add_add_right]
  exact le_min ((min_le_left ..).trans (le_add_of_nonneg_right he))
    ((min_le_right ..).trans (by linarith only [hm]))

/-- The selected spectral charge and the exterior matching charge can be
added inside one truncation on the true support/parity class. -/
theorem matchingClassExterior_bound (W : Finset T) (side : T → Bool) (w γ base debt guard loss : T → ℝ)
    (x y P A e d cap z₀ z₁ H ε : ℝ) (he : 0 ≤ e) (hd : 0 ≤ d) (hc : 0 ≤ cap) (hx : |x| ≤ A+e)
    (hy : |y| ≤ A+e) (hP : P ≤ x+y+d*e) (hz₀ : 0 ≤ z₀) (hz₁ : 0 ≤ z₁) (hε : 0 ≤ ε)
    (hH : H ≤ z₀+z₁+ε) (hw : ∀ t∈W,0 ≤ w t ∧ w t ≤ cap) (hγ : ∀ t∈W,0 ≤ γ t ∧ γ t ≤ cap)
    (hguard : ∀ t∈W,loss t ≤ guard t) (hbase : ∀ t∈W,loss t ≤ base t)
    (hcredit : ∀ t∈W,loss t ≤ base t+debt t-w t*(if side t then x else y)-γ t*(if side t then z₀ else z₁)) :
    (∑ t∈W,loss t) ≤ matchingClassExteriorPrice W side w γ base debt guard P A H+
      (W.card:ℝ)*cap*((d+1)*e+ε) := by
  classical
  let d' (t) := debt t-γ t*(if side t then z₀ else z₁)
  let a := matchingClassWeight W side γ true
  let b := matchingClassWeight W side γ false
  let K := (W.card:ℝ)*cap
  have hn : ∀ s,0 ≤ matchingClassWeight W side γ s := fun s => sum_nonneg fun t ht => by
    split_ifs <;> first | exact (hγ t ht).1 | exact le_rfl
  have hak : a ≤ K := (sum_le_sum (fun t (ht : t∈W) => show (if side t=true then γ t else 0) ≤ cap from by
    split_ifs <;> first | exact (hγ t ht).2 | exact hc)).trans_eq (by simp [K])
  have hc' := positive_coeff (hn true) (hn false) hak hz₀ hz₁ hH hε
  have hD : (∑ t∈W,d' t)=(∑ t∈W,debt t)-(a*z₀+b*z₁) := by
    unfold d'
    rw [sum_sub_distrib]
    congr 1
    dsimp only [a,b,matchingClassWeight]
    rw [sum_mul,sum_mul,←sum_add_distrib]
    exact sum_congr rfl fun t _ => by cases side t <;> simp
  have hword (t) (ht : t∈W) : loss t ≤ base t+d' t-w t*(if side t then x else y) := by
    dsimp only [d']
    linarith only [hcredit t ht]
  have hprice := matchingClassPrice_bound W side w base d' guard loss x y P A e d cap he hd hc hx hy hP hw hguard hbase hword
  have hm : matchingClassPrice W side w base d' guard P A ≤ matchingClassExteriorPrice W side w γ base debt guard P A H+K*ε := by
    unfold matchingClassPrice matchingClassExteriorPrice
    rw [hD]
    apply debit_shift (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hc) hε)
    change _ + min a b*H - _ ≤ _ + K*ε
    linarith only [hc']
  calc _ ≤ (matchingClassExteriorPrice W side w γ base debt guard P A H+K*ε)+K*(d+1)*e := hprice.trans (add_le_add hm le_rfl)
       _ = _ := by dsimp only [K];ring

end Sarkozy.RecordInduction.Selected.Repair
