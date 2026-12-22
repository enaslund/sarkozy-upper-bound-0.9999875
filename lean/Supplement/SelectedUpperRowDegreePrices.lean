module

public import Supplement.SelectedUpperRowCountRatios

/-! Completion counts along explicit orders for the pinned EE, FE, EF and FF
one-layer graphs. Only the observed pair of the folded FF graph uses a
three-neighbour step. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RowCounts.Reserved

open Finset Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVLaws

abbrev Vertex := Fin 3 × Fin 3 × Fin 1

def field (b : Bool) : FieldType (Fin 3) := if b then typeF else typeE

theorem proper (b : Bool) : (field b).Proper := by cases b <;> first | exact typeF_proper | exact typeE_proper

def graph (a b : Bool) : OrientedGraph Vertex := twoLayerGraph (field a) (field b) (proper a) (proper b) _

def pins (mid : Bool) : Finset Vertex :=
  if mid then rowSet (Equiv.refl _) 1 else offSet (Equiv.refl _) 2

def order : Bool → Bool → Bool → List Vertex
  | false, false, false => [(2,2,0), (2,1,0), (2,0,0)]
  | false, false, true => [(2,2,0), (2,1,0), (2,0,0), (0,2,0), (0,1,0), (0,0,0)]
  | false, true, false => [(2,2,0), (2,0,0), (2,1,0)]
  | false, true, true => [(2,0,0), (0,2,0), (2,2,0), (0,0,0), (2,1,0), (0,1,0)]
  | true, false, false => [(2,2,0), (2,1,0), (2,0,0)]
  | true, false, true => [(2,2,0), (0,1,0), (2,0,0), (0,2,0), (2,1,0), (0,0,0)]
  | true, true, false => [(2,2,0), (2,1,0), (2,0,0)]
  | true, true, true => [(2,2,0), (0,0,0), (2,1,0), (0,2,0), (2,0,0), (0,1,0)]

private def degree (G : OrientedGraph Vertex) (A : Finset Vertex) (v : Vertex) : ℕ :=
  (A.filter (fun w => (w,v) ∈ G.E ∨ (v,w) ∈ G.E)).card

private def profile (G : OrientedGraph Vertex) : Finset Vertex → List Vertex → List ℕ
  | _, [] => []
  | A, v :: l => degree G A v :: profile G (insert v A) l

def heavy (a b mid : Bool) : Bool := a && b && !mid

private theorem orders : ∀ a b mid,
    let l := order a b mid
    let A := pins mid
    let D := profile (graph a b) A l
    l.Nodup ∧ ((Finset.univ : Finset Vertex) ⊆ A ∪ l.toFinset) ∧
    l.all (fun v => decide (v ∉ A)) = true ∧
    D.all (· ≤ 3) = true ∧ (D.filter (· > 2)).length = (if heavy a b mid then 1 else 0) ∧
    (D.filter (· ≤ 2)).length ≤ (if mid then 6 else 3) := by
  intro a b mid
  cases a <;> cases b <;> cases mid <;> decide +kernel

noncomputable def low (q : ℝ) := 1+40/q
noncomputable def high (q : ℝ) := 1+5/√q

private theorem step_prices {q : ℝ} (hq : 10^8 ≤ q) {t : ℕ} (ht : t ≤ 3) :
    stepUpper q t ≤ (if t≤2 then low q else high q)*stepLower q 9 t := by
  have hp : 0 < q := by linarith
  have hs : (10000:ℝ) ≤ √q := (Real.le_sqrt (by norm_num) hp.le).mpr (by linarith)
  have hs0 : 0 < √q := by linarith
  have hsq := Real.sq_sqrt hp.le
  have hL : 0 ≤ low q := by unfold low; positivity
  have hH : 0 ≤ high q := by unfold high; positivity
  have hpos : 0 ≤ (if t≤2 then low q else high q) := by split_ifs <;> assumption
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) hpos)
  interval_cases t <;> norm_num [stepUpper,softError,gradedA,gradedB,low,high] <;>
    field_simp [hp.ne',hs0.ne'] <;> nlinarith [congrArg (fun x : ℝ => x*√q) hsq]

private noncomputable def price (q : ℝ) (D : List ℕ) :=
  high q ^ (D.filter (· > 2)).length * low q ^ (D.filter (· ≤ 2)).length

private theorem profile_price (q : ℝ) (hq : 10^8 ≤ q) (G : OrientedGraph Vertex) (A : Finset Vertex)
    (l : List Vertex) (ht : ∀ t ∈ profile G A l, t ≤3) :
    upperProd G q A l ≤ price q (profile G A l)*lowerProd G q 9 A l := by
  induction l generalizing A with
  | nil => simp [upperProd,lowerProd,profile,price]
  | cons v l ih =>
    let t := degree G A v
    let D := profile G (insert v A) l
    have hs := step_prices hq (t := t) (ht _ (List.mem_cons_self ..))
    have hi := ih (insert v A) (fun k hk => ht _ (List.mem_cons_of_mem _ hk))
    have hp : 0 ≤ (if t ≤ 2 then low q else high q) := by
      split_ifs <;> dsimp only [low,high] <;> positivity
    have step := mul_le_mul hs hi (upperProd_nonneg G (by linarith) _ _)
      (mul_nonneg hp (le_max_left _ _))
    apply step.trans_eq
    change _ = price q (t::D) * (stepLower q 9 t * lowerProd G q 9 (insert v A) l)
    change (_ * _) * (price q D * _) = _
    by_cases hc : t ≤ 2
    · simp [price,hc,not_lt.mpr hc,pow_succ]; ring
    · simp [price,hc,lt_of_not_ge hc,pow_succ]; ring

noncomputable def rate (q : ℝ) (a b mid : Bool) : ℝ :=
  (if heavy a b mid then high q else 1) * low q ^ (if mid then 6 else 3 : ℕ)

theorem completion {p : ℕ} [Fact p.Prime] (hp : 10^8 ≤ p) (w : WeilBound (ZMod p))
    (a b mid : Bool) : CountRatio (graph a b) (pins mid) p (rate p a b mid) := by
  obtain ⟨hn,hcov,hoff,ht,hh,hl⟩ := orders a b mid
  let G := graph a b
  let A := pins mid
  let l := order a b mid
  let D := profile G A l
  have hq : (10:ℝ)^8 ≤ p := by exact_mod_cast hp
  have hp₀ : 0 < (p:ℝ) := by linarith
  have price_le : price p D ≤ rate p a b mid := by
    dsimp only [price,rate]
    rw [show (D.filter (· > 2)).length = _ from hh]
    have hu := pow_le_pow_right₀ (show 1 ≤ low p by unfold low; linarith [show 0 ≤ 40/(p:ℝ) by positivity]) hl
    have h : 0 ≤ high p := by unfold high; positivity
    cases hc : heavy a b mid
    · simpa [D,hc] using hu
    · simpa [D,hc] using mul_le_mul_of_nonneg_left hu h
  intro x y hx hy
  have h₁ := (extCount_bounds w G (n := 9) (by decide) l A x hn (fun v => by simpa only [Finset.mem_union,List.mem_toFinset] using hcov (Finset.mem_univ v)) (fun v hv => of_decide_eq_true (List.all_eq_true.mp hoff v hv)) hx).2
  have h₂ := (extCount_bounds w G (n := 9) (by decide) l A y hn (fun v => by simpa only [Finset.mem_union,List.mem_toFinset] using hcov (Finset.mem_univ v)) (fun v hv => of_decide_eq_true (List.all_eq_true.mp hoff v hv)) hy).1
  rw [ZMod.card] at h₁ h₂
  have pp : 0 ≤ price p D := by unfold price high low; positivity
  exact h₁.trans ((profile_price p hq G A l (fun t hm => of_decide_eq_true (List.all_eq_true.mp ht t hm))).trans ((mul_le_mul_of_nonneg_left h₂ pp).trans
    (mul_le_mul_of_nonneg_right price_le (Nat.cast_nonneg _))))

end Sarkozy.RecordInduction.UpperPrime.RowCounts.Reserved
