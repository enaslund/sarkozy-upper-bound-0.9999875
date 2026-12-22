module

public import Sarkozy.RecordExpansion.Monomials

/-! Even and odd price sums over a specified set of comparison atoms.
These are the two different finite-upper factors in §24a. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperParity

open Finset Sarkozy.RecordExpansion Choice
variable {J : Type*} [Fintype J] [DecidableEq J] {T : J → Type*}
  [∀ b,Fintype (T b)] [∀ b,DecidableEq (T b)]
variable (π : ∀ b,T b → ChangeType → ℝ)

omit [∀ b,DecidableEq (T b)] in
theorem sum_odd :
    ∑ ω ∈ univ.filter (fun ω : Choice T => Odd (skewCount ω)),monomial π ω =
      ((∏ b, (1+symTotal π b+skewTotal π b))-∏ b, (1+symTotal π b-skewTotal π b))/2 := by
  rw [sum_filter,←sum_monomial,←sum_signed_monomial,←sum_sub_distrib,sum_div]
  apply sum_congr rfl
  intro ω _
  split_ifs with ho
  · rw [ho.neg_one_pow]
    ring
  · rw [(Nat.not_odd_iff_even.mp ho).neg_one_pow]
    ring

/-- Zero the prices off the physical set before completing its parity sums. -/
def onSet (s : Finset J) (b : J) (t : T b) (e : ChangeType) : ℝ :=
  if b ∈ s then π b t e else 0

omit [∀ b,Fintype (T b)] [∀ b,DecidableEq (T b)] in
private theorem restricted_monomial (s : Finset J) (ω : Choice T) :
    monomial (onSet π s) ω = if ω.support ⊆ s then monomial π ω else 0 := by
  classical
  by_cases hs : ω.support ⊆ s
  · rw [ite_eq_left hs]
    apply prod_congr rfl
    intro b _
    cases h : ω b with
    | none => rfl
    | some t =>
      have hb := hs (show b ∈ ω.support by simp [support,h])
      simp [entryPrice,onSet,hb]
  · rw [ite_eq_right hs]
    obtain ⟨b,hb,hn⟩ := not_subset.mp hs
    apply prod_eq_zero (mem_univ b)
    cases h : ω b with
    | none => simp [support,h] at hb
    | some t => simp [entryPrice,onSet,hn]

omit [∀ b,DecidableEq (T b)] in
private theorem totals (s : Finset J) :
    (∑ b,symTotal (onSet π s) b) = ∑ b ∈ s,symTotal π b ∧
    (∑ b,skewTotal (onSet π s) b) = ∑ b ∈ s,skewTotal π b := by
  have h (e : ChangeType) (b : J) : (∑ t,onSet π s b t e) = if b∈s then ∑ t,π b t e else 0 := by
    by_cases h : b∈s <;> simp [h,onSet]
  have eqs : univ.filter (fun b => b ∈ s) = s := by ext b; simp
  constructor <;> simp only [symTotal,skewTotal,h,←sum_filter,eqs]

/-- The squarefree sums on nonempty choices have separate cosh and sinh
bounds. The empty even word has weight exactly one. -/
theorem bounds (s : Finset J) (hπ : ∀ b t e, 0 ≤ π b t e) :
    let words := (univ.erase (empty : Choice T)).filter (fun ω => ω.support ⊆ s)
    (∑ ω ∈ words.filter (fun ω => Even (skewCount ω)), monomial π ω) ≤
      Real.exp (∑ b ∈ s,symTotal π b)*Real.cosh (∑ b ∈ s,skewTotal π b)-1 ∧
    (∑ ω ∈ words.filter (fun ω => Odd (skewCount ω)), monomial π ω) ≤
      Real.exp (∑ b ∈ s,symTotal π b)*Real.sinh (∑ b ∈ s,skewTotal π b) := by
  classical
  let P := onSet π s
  have hn b t e : 0 ≤ P b t e := by by_cases h : b∈s <;> simp [P,onSet,h,hπ]
  have He := sum_monomial_selections_le hn
  have Ho := (prod_bounds (symTotal P) (skewTotal P) (fun b => sum_nonneg fun t _ => hn b t .sym)
    (fun b => sum_nonneg fun t _ => hn b t .skew) univ).2.2.2
  have oe : (∑ ω ∈ univ.filter (fun ω : Choice T => Odd (skewCount ω)),monomial P ω) ≤
      Real.exp (∑ b,symTotal P b)*Real.sinh (∑ b,skewTotal P b) := by
    rw [sum_odd]
    linarith only [Ho]
  have H := totals π s
  dsimp only [P] at He oe
  rw [H.1,H.2] at He oe
  have erase : univ.erase (empty : Choice T) = univ.filter (fun ω => ω ≠ empty) := by
    ext ω
    simp
  have fold (test : Choice T → Prop) [DecidablePred test] :
      ∑ ω ∈ (((univ.erase (empty : Choice T)).filter (fun ω => ω.support ⊆ s)).filter test),monomial π ω =
        ∑ ω ∈ univ.filter (fun ω => ω ≠ empty ∧ test ω),monomial (onSet π s) ω := by
    rw [erase]
    simp only [filter_filter,sum_filter]
    apply sum_congr rfl
    intro ω _
    rw [restricted_monomial]
    by_cases a : ω = empty <;> by_cases b : ω.support ⊆ s <;> by_cases c : test ω <;> simp [a,b,c]
  constructor
  · exact (fold (fun ω => Even (skewCount ω))).le.trans He
  · apply (fold (fun ω => Odd (skewCount ω))).le.trans
    have rempty (ω : Choice T) : (ω ≠ empty ∧ Odd (skewCount ω)) ↔ Odd (skewCount ω) := by
      by_cases h : ω = empty
      · simp [h,skewCount_empty]
      · simp [h]
    simpa only [rempty] using oe

end Sarkozy.RecordInduction.UpperParity
