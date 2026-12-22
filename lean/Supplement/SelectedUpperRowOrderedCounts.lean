module

public import Supplement.SelectedUpperRowMiddleRange

/-! A completion-count comparison that charges the labelled neighbours at each
actual insertion. The integer cost is in hundredths of a Weil coefficient. -/
@[expose] public section

namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrderedCounts

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings

/-- The square-root coefficient in the signed-neighbourhood bound. -/
def leading (t : ℕ) : ℕ := if t < 3 then 0 else (t-3)*2^(t-1)+2

/-- The factor 2 covers both sides of a completion-count ratio. The small
slack pays its denominator and the excluded labels for every prime ≥ 10^14. -/
def charge (t : ℕ) : ℕ := 201 * leading t + 1

private theorem coefficients {t : ℕ} (ht : t ≤ 10) :
    gradedA t = (leading t : ℝ) ∧ gradedB t ≤ 511 ∧ leading t ≤ 3586 := by
  interval_cases t <;> norm_num [gradedA, gradedB, leading]

/-- One physical insertion, valid throughout the selected prime bands. -/
theorem step {p n t : ℕ} (hp : 10^14 ≤ p) (hn : n ≤ 36) (ht : t ≤ 10) :
    stepUpper (p:ℝ) t ≤ Real.exp ((charge t : ℝ)/(100*√(p:ℝ))) * stepLower p n t := by
  let s := √(p:ℝ)
  let a : ℝ := leading t
  have big : (10:ℝ)^14 ≤ p := by exact_mod_cast hp
  have hs : 10^7 ≤ s := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr (by linarith)
  have hs0 : 0 < s := by linarith
  have sq : s*s=p := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have ps : 10^7*s ≤ p := (mul_le_mul_of_nonneg_right hs hs0.le).trans_eq sq
  obtain ⟨hA,hB,ha⟩ := coefficients ht
  have a0 : 0 ≤ a := Nat.cast_nonneg _
  have a1 : a ≤ 3586 := by dsimp only [a]; exact_mod_cast ha
  have err : softError p t ≤ a*s+511 := by simpa only [softError,hA,s,a] using add_le_add_right hB (a*s)
  have cap : (2:ℝ)^t*n ≤ 36864 := by
    have h := mul_le_mul (pow_le_pow_right₀ (by norm_num : 1≤(2:ℝ)) ht)
      (show (n:ℝ) ≤ 36 by exact_mod_cast hn) (Nat.cast_nonneg _) (by positivity)
    norm_num at h
    exact h
  let L : ℝ := p-softError p t-2^t*n
  have lower : 999/1000*(p:ℝ) ≤ L := by
    dsimp only [L]
    linarith only [err,cap,mul_le_mul_of_nonneg_right a1 hs0.le,hs,ps]
  have ac : 0 ≤ 201*a+1 := by positivity
  have loss : (2*softError p t+2^t*n)*(100*s) ≤ (201*a+1)*L := by
    have budget : 100*(2*softError p t+2^t*n) ≤ (201*a+1)*(999/1000)*s := by
      nlinarith only [err,cap,hs,mul_nonneg a0 hs0.le]
    calc
      _ = (100*(2*softError p t+2^t*n))*s := by ring
      _ ≤ (201*a+1)*(999/1000)*s*s := mul_le_mul_of_nonneg_right budget hs0.le
      _ = (201*a+1)*(999/1000*(p:ℝ)) := by rw [←sq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left lower ac
  have dc : (charge t : ℝ) = 201*a+1 := by simp [charge,a]
  have one : (p:ℝ)+softError p t ≤ (1+(charge t:ℝ)/(100*s))*L := by
    rw [dc,add_mul,one_mul,div_mul_eq_mul_div]
    have h := (le_div_iff₀ (by positivity : (0:ℝ)<100*s)).mpr loss
    dsimp only [L] at h ⊢
    linarith only [h]
  have l0 : 0 ≤ L := (by positivity : (0:ℝ) ≤ 999/1000*(p:ℝ)).trans lower
  have e := Real.add_one_le_exp ((charge t:ℝ)/(100*s))
  rw [add_comm] at e
  have H := div_le_div_of_nonneg_right (one.trans (mul_le_mul_of_nonneg_right e l0)) (by positivity : (0:ℝ) ≤ 2^t)
  unfold stepUpper stepLower
  apply H.trans
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_nonneg _)

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Numbers of labelled neighbours, in insertion order. -/
def degrees (count : Finset V → V → ℕ) : Finset V → List V → List ℕ
  | _, [] => []
  | A, v :: vs => count A v :: degrees count (insert v A) vs

def cost (ds : List ℕ) := (ds.map charge).sum

/-- A checkable witness for a completion-count price. -/
structure Order (count : Finset V → V → ℕ) (A : Finset V) (price : ℕ) where
  vertices : List V
  nodup : vertices.Nodup
  cover : ∀ v, v ∈ A ∨ v ∈ vertices
  fresh : ∀ v ∈ vertices, v ∉ A
  degree : ∀ t ∈ degrees count A vertices, t ≤ 10
  budget : cost (degrees count A vertices) ≤ price

omit [Fintype V] in
private theorem prod {p n : ℕ} (hp : 10^14 ≤ p) (hn : n≤36) (G : OrientedGraph V)
    (count : Finset V → V → ℕ) (hc : ∀ A v, nbrCount G A v=count A v)
    (A : Finset V) (vs : List V) (hd : ∀ t ∈ degrees count A vs, t≤10) :
    upperProd G p A vs ≤ Real.exp ((cost (degrees count A vs):ℝ)/(100*√(p:ℝ))) * lowerProd G p n A vs := by
  induction vs generalizing A with
  | nil => simp [degrees,cost,upperProd,lowerProd]
  | cons v vs ih =>
    have h1 := step hp hn (hd _ (List.mem_cons_self ..))
    have h2 := ih (insert v A) (fun t ht => hd t (List.mem_cons_of_mem _ ht))
    rw [←hc A v] at h1
    have h := mul_le_mul h1 h2 (upperProd_nonneg G (Nat.cast_nonneg p) vs (insert v A))
      (mul_nonneg (Real.exp_nonneg _) (le_max_left _ _))
    simp only [upperProd,lowerProd,degrees,cost,List.map_cons,List.sum_cons,Nat.cast_add,add_div,Real.exp_add]
    rw [hc]
    rw [hc] at h
    exact h.trans_eq (by unfold cost; ring)

theorem countRatio {p : ℕ} [Fact p.Prime] (hp : 10^14 ≤ p) (W : WeilBound (ZMod p))
    (G : OrientedGraph V) (n : Fintype.card V ≤ 36) (count : Finset V → V → ℕ)
    (hc : ∀ A v, nbrCount G A v=count A v) (A : Finset V) {price : ℕ} (o : Order count A price) :
    RowCounts.CountRatio G A p (Real.exp ((price:ℝ)/(100*√(p:ℝ)))) := by
  intro x y hx hy
  obtain ⟨_,upper⟩ := extCount_bounds W G n o.vertices A x o.nodup o.cover o.fresh hx
  obtain ⟨lower,_⟩ := extCount_bounds W G n o.vertices A y o.nodup o.cover o.fresh hy
  rw [ZMod.card] at upper lower
  have H := prod hp (le_refl 36) G count hc A o.vertices o.degree
  have priceLe := div_le_div_of_nonneg_right (show (cost (degrees count A o.vertices):ℝ)≤price by exact_mod_cast o.budget)
    (by positivity : (0:ℝ)≤100*√(p:ℝ))
  exact upper.trans (H.trans (mul_le_mul (Real.exp_le_exp.mpr priceLe) lower
    (lowerProd_nonneg ..) (Real.exp_nonneg _)))

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrderedCounts
