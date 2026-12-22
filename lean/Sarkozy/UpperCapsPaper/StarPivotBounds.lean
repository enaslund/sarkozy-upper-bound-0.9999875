module

public import Sarkozy.UpperCapsPaper.StarPivotRows
public import Sarkozy.SecondOrder.PivotSums
public import Sarkozy.SecondOrder.GraphPinned
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# First LL20 and LL22 star estimates at X = 167 · 2⁴⁰

The normalization here is M/r for the centred norm and z/r² for the mean.
At each pivot we bound D² by the square of a rational witness and K by
another rational witness. Their validity at an upper endpoint for r gives
the same estimates throughout the interval. Summing the previous cross terms
is the ordered-star estimate of Proposition 15.26.
-/

@[expose] public section

namespace Sarkozy.UpperCapsPaper.StarPivot

def firstBand : Nat := 167 * 2 ^ 40

/-- An upward rounding of 1 / √firstBand. -/
def rHi : ℚ := 73797534230626759950814 / 10 ^ 30

def Row.D (w : Row) : ℚ := (w.sqrtUnits : ℚ) / 10 ^ 12

def Row.K (w : Row) : ℚ := (w.meanUnits : ℚ) / 10 ^ 12

/-- Coefficients of the affine relative count error e = α r + β / X.
All degrees in these two roots are at least three. -/
def Row.α (w : Row) : Nat := (w.degree - 3) * 2 ^ (w.degree - 1) + 2

def Row.β (w : Row) : Nat := 2 ^ (w.degree - 1) - 1 + 36 * 2 ^ w.degree

/-- Numerators of D² = (A + r(B + r C))/(1-e) and K = (E + r F)/(1-e).
Both internal degrees are even, so their halves are integers. -/
def Row.B (w : Row) : Nat := 2 ^ w.degree *
  (2 * w.group.u * w.group.v + (w.degree / 2 + 1) * w.group.u ^ 2 + w.group.l ^ 2)

def Row.C (w : Row) : Nat := 2 ^ w.degree *
  (2 * w.group.w * w.group.x + w.degree / 2 * w.group.w ^ 2)

def Row.E (w : Row) : Nat := 2 ^ w.degree * (w.group.v + w.degree / 2 * w.group.u)

def Row.F (w : Row) : Nat := 2 ^ w.degree * (w.group.x + (w.degree / 2 + 35) * w.group.w)

noncomputable def Row.den (w : Row) (r : ℝ) : ℝ := 1 - (w.α * r + (w.β : ℝ) / firstBand)

noncomputable def Row.second (w : Row) (r : ℝ) : ℝ :=
  (w.group.a + r * (w.B + r * w.C)) / w.den r

noncomputable def Row.first (w : Row) (r : ℝ) : ℝ := (w.E + r * w.F) / w.den r

open SecondOrder

/-- Agreement of a finite signed-support group with the six sums of Proposition 15.26. -/
def Group.agreesWith {ι : Type*} [Fintype ι] (g : Group) (b : ι → ℝ) (s : ι → ℕ) : Prop :=
  pivA b = g.a ∧ pivL b = g.l ∧ pivU b s = g.u ∧
    pivV b s = g.v ∧ pivW b s = g.w ∧ pivX b s = g.x

/-- The pinned law excludes the other 35 labels; the row's uniform error bound
uses 36 labels and the first-band anchor in the constant term. -/
theorem graphCountError_row {p : Nat} [Fact p.Prime] {U : Type*} [Fintype U] [DecidableEq U]
    (G : Labellings.OrientedGraph U) (j : U) (w : Row) (hn : Fintype.card U = 36)
    (hd : (graphNbrs G j).card = w.degree) (ht : w.degree = 8 ∨ w.degree = 10)
    (hp : firstBand ≤ p) :
    graphCountError (p := p) G j ≤ w.α * (1 / Real.sqrt p) + (w.β : ℝ) / firstBand := by
  have hX : (0 : ℝ) < firstBand := by norm_num [firstBand]
  have hXp : (firstBand : ℝ) ≤ p := by exact_mod_cast hp
  unfold graphCountError Labellings.softError Row.α Row.β
  rw [hd, hn]
  rcases ht with h | h <;> rw [h] <;>
    norm_num [Labellings.gradedA, Labellings.gradedB, add_div, mul_div_assoc, Real.sqrt_div_self']
  all_goals
    have hrec : (1 : ℝ)/p ≤ 1/firstBand := one_div_le_one_div_of_le hX hXp
    have hrec0 : 0 ≤ (1:ℝ)/p := by positivity
    simp only [div_eq_mul_inv, one_mul] at hrec hrec0 ⊢
    linarith

/-- The row evaluator is the moment formula used by the analytic Lean proof, at
the certified count error. Each root degree has no odd half-degree rounding. -/
theorem row_moments {ι : Type*} [Fintype ι] (w : Row) (r : ℝ)
    (b : ι → ℝ) (s : ι → ℕ) (h : w.group.agreesWith b s) (hd : w.degree % 2 = 0) :
    let e := w.α * r + (w.β : ℝ) / firstBand
    SecondOrder.pivD2 r w.degree e b s = w.second r ∧
    SecondOrder.pivK r w.degree 36 e b s = w.first r := by
  obtain ⟨hA,hL,hU,hV,hW,hX⟩ := h
  have hd' : (w.degree : ℝ) / 2 = (w.degree / 2 : Nat) := by
    apply (div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)).2
    exact_mod_cast (show w.degree = w.degree / 2 * 2 by omega)
  dsimp only
  simp only [SecondOrder.pivD2, SecondOrder.pivE, SecondOrder.pivK, Row.second,
    Row.first, Row.den, Row.B, Row.C, Row.E, Row.F, hA, hL, hU, hV, hW, hX, hd']
  push_cast
  constructor <;> ring

def good (w : Row) : Prop :=
  let δ := 1 - (w.α * rHi + (w.β : ℚ) / firstBand)
  0 < δ ∧ w.group.a + rHi * (w.B + rHi * w.C) ≤ w.D ^ 2 * δ ∧
    w.E + rHi * w.F ≤ w.K * δ

instance (w : Row) : Decidable (good w) := by unfold good; infer_instance

theorem good_sound (w : Row) (hw : good w) {r : ℝ} (hr : 0 ≤ r) (ht : r ≤ (rHi : ℝ)) :
    0 ≤ w.second r ∧ w.second r ≤ (w.D : ℝ) ^ 2 ∧
    0 ≤ w.first r ∧ w.first r ≤ (w.K : ℝ) := by
  rcases hw with ⟨hpos, hD, hK⟩
  have hrHi := hr.trans ht
  have hd : 0 < w.den (rHi : ℝ) := by simpa [Row.den] using ((Rat.cast_lt (K := ℝ)).2 hpos)
  have hD' : (w.group.a : ℝ) + (rHi : ℝ) * (w.B + (rHi : ℝ) * w.C) ≤
      (w.D : ℝ) ^ 2 * w.den (rHi : ℝ) := by simpa [Row.den] using ((Rat.cast_le (K := ℝ)).2 hD)
  have hK' : (w.E : ℝ) + (rHi : ℝ) * w.F ≤
      (w.K : ℝ) * w.den (rHi : ℝ) := by simpa [Row.den] using ((Rat.cast_le (K := ℝ)).2 hK)
  have hden : w.den (rHi : ℝ) ≤ w.den r := by
    unfold Row.den
    gcongr
  have hden0 := lt_of_lt_of_le hd hden
  have hk : 0 ≤ (w.K : ℝ) := by unfold Row.K; positivity
  refine ⟨div_nonneg (by positivity) hden0.le, (div_le_iff₀ hden0).2 ?_,
          div_nonneg (by positivity) hden0.le, (div_le_iff₀ hden0).2 ?_⟩
  · exact (show (w.group.a : ℝ) + r * (w.B + r * w.C) ≤ _ from by gcongr).trans
      (hD'.trans (mul_le_mul_of_nonneg_left hden (sq_nonneg _)))
  · exact (show (w.E : ℝ) + r * w.F ≤ _ from by gcongr).trans
      (hK'.trans (mul_le_mul_of_nonneg_left hden hk))

/-- Sum D² + 2r K ∑D_earlier, carrying the sum of the earlier D's. -/
noncomputable def squared (r previous : ℝ) : List Row → ℝ
  | [] => 0
  | w :: ws => w.second r + 2*r*w.first r*previous +
      squared r (previous + Real.sqrt (w.second r)) ws

def squaredCap (previous : ℚ) : List Row → ℚ
  | [] => 0
  | w :: ws => w.D ^ 2 + 2*rHi*w.K*previous + squaredCap (previous+w.D) ws

noncomputable def meanSum (r : ℝ) (rows : List Row) : ℝ :=
  36 + (rows.map fun w => w.first r).sum

def meanCap (rows : List Row) : ℚ := 36 + (rows.map Row.K).sum

theorem squared_le (rows : List Row) (hrows : ∀ w ∈ rows, good w)
    {r a : ℝ} {b : ℚ} (hr : 0 ≤ r) (ht : r ≤ (rHi : ℝ))
    (ha : 0 ≤ a) (hb : a ≤ (b : ℝ)) : squared r a rows ≤ (squaredCap b rows : ℝ) := by
  induction rows generalizing a b with
  | nil => simp [squared, squaredCap]
  | cons w ws ih =>
    obtain ⟨h0,hD,h1,hK⟩ := good_sound w (hrows w (by simp)) hr ht
    have hD0 : 0 ≤ (w.D : ℝ) := by unfold Row.D; positivity
    have hK0 := h1.trans hK
    have ht0 := hr.trans ht
    have hs := (Real.sqrt_le_iff).2 ⟨hD0,hD⟩
    have hrec := ih (fun u hu => hrows u (by simp [hu]))
      (a := a + Real.sqrt (w.second r)) (b := b+w.D) (by positivity)
      (by push_cast; linarith)
    simp only [squared, squaredCap, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat]
    gcongr

theorem mean_le (rows : List Row) (hrows : ∀ w ∈ rows, good w)
    {r : ℝ} (hr : 0 ≤ r) (ht : r ≤ (rHi : ℝ)) : meanSum r rows ≤ (meanCap rows : ℝ) := by
  unfold meanSum meanCap
  push_cast
  induction rows with
  | nil => simp
  | cons w ws ih =>
    have hw := (good_sound w (hrows w (by simp)) hr ht).2.2.2
    have hws := ih (fun u hu => hrows u (by simp [hu]))
    simp at *
    linarith

theorem firstBand_r_le : 1 / Real.sqrt firstBand ≤ (rHi : ℝ) := by
  have hx : (0:ℝ) < firstBand := by norm_num [firstBand]
  have hr : (0:ℝ) < (rHi : ℝ) := by norm_num [rHi]
  have hm : (1 : ℝ) ≤ (rHi : ℝ)^2 * firstBand := by norm_num [firstBand, rHi]
  rw [div_le_iff₀ (Real.sqrt_pos.2 hx)]
  nlinarith [Real.sq_sqrt hx.le, Real.sqrt_nonneg (firstBand : ℝ),
    mul_nonneg hr.le (Real.sqrt_nonneg (firstBand : ℝ)), mul_pow (rHi : ℝ) (Real.sqrt firstBand) 2]

/-- The square root of the ordered sum gives the normalized norm M/r. -/
noncomputable def normValue (r : ℝ) (rows : List Row) : ℝ := Real.sqrt (squared r 0 rows)

private theorem caps {rows means : List Row} {M Z : ℚ}
    (hne : ∀ w ∈ rows, good w) (hme : ∀ w ∈ means, good w)
    (hM : 0 ≤ M ∧ squaredCap 0 rows ≤ M ^ 2) (hZ : meanCap means ≤ Z)
    {r : ℝ} (hr : 0 ≤ r) (ht : r ≤ (rHi : ℝ)) :
    normValue r rows ≤ M ∧ meanSum r means ≤ Z := by
  constructor
  · apply Real.sqrt_le_iff.mpr
    constructor
    · exact_mod_cast hM.1
    · apply (squared_le rows hne (a := 0) (b := 0) hr ht le_rfl (by simp)).trans
      exact_mod_cast hM.2
  · exact (mean_le means hme hr ht).trans (by exact_mod_cast hZ)

/-- At the first anchor, using the matching norm/mean permutations certified by
`LL20_normRows_agree` and `LL20_meanRows_agree`, respectively. The same bounds
hold for every smaller r when the fixed first-anchor count constant β/X is used. -/
theorem LL20_first_band {r : ℝ} (hr : 0 ≤ r) (ht : r ≤ 1 / Real.sqrt firstBand) :
    normValue r LL20_normRows ≤ ((312682963 / 100000 : ℚ) : ℝ) ∧
    meanSum r LL20_meanRows ≤ (2359270230 : ℚ) := by
  apply caps (M := 312682963/100000) (Z := 2359270230)
    (rows := LL20_normRows) (means := LL20_meanRows)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr
    (ht.trans firstBand_r_le)

theorem LL22_first_band {r : ℝ} (hr : 0 ≤ r) (ht : r ≤ 1 / Real.sqrt firstBand) :
    normValue r LL22_normRows ≤ ((118422565 / 100000 : ℚ) : ℝ) ∧
    meanSum r LL22_meanRows ≤ (1058941073 : ℚ) := by
  apply caps (M := 118422565/100000) (Z := 1058941073)
    (rows := LL22_normRows) (means := LL22_meanRows)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hr
    (ht.trans firstBand_r_le)

/-- The first printed LL20 cap, retaining the separate nonstar, coincidence and
spectral estimates as explicit inputs. Here n and c are divided by r, and
the star mean returned by `meanSum` is divided by r². -/
theorem LL20_first_cap {r n c g : ℝ} (hr : 0 ≤ r) (ht : r ≤ 1 / Real.sqrt firstBand)
    (hn : 0 ≤ n) (hc : 0 ≤ c)
    (hN : n ≤ 1271455077 / 100000) (hC : c ≤ 18594798 / 1000000)
    (hG : g ≤ 12846887531 / 1000000) :
    let m := normValue r LL20_normRows
    let z := meanSum r LL20_meanRows
    ((m+n+c)/(1 - 2*z*r^2 - (n+c)*r))^2 / (1-g*r) < 252265000 := by
  dsimp only
  obtain ⟨hM,hZ⟩ := LL20_first_band hr ht
  have hRH := ht.trans firstBand_r_le
  have hR0 : 0 ≤ (rHi : ℝ) := hr.trans hRH
  have hden : 99903462 / 10^8 ≤ 1 - 2 * meanSum r LL20_meanRows * r ^ 2 - (n+c)*r := by
    calc
      _ ≤ 1 - 2*(2359270230:ℝ)*(rHi:ℝ)^2 -
          (1271455077/100000+18594798/1000000)*(rHi:ℝ) := by norm_num [rHi]
      _ ≤ _ := by gcongr; norm_cast
  have hlast : 99905193 / 10^8 ≤ 1-g*r := by
    calc
      _ ≤ 1 - (12846887531 / 1000000 : ℝ) * (rHi : ℝ) := by norm_num [rHi]
      _ ≤ _ := by gcongr
  have hden0 : 0 < 1 - 2 * meanSum r LL20_meanRows * r ^ 2 - (n+c)*r := by linarith
  have hlast0 : 0 < 1-g*r := by linarith
  have hm0 : 0 ≤ normValue r LL20_normRows := Real.sqrt_nonneg _
  have hfrac : (normValue r LL20_normRows+n+c)/(1-2*meanSum r LL20_meanRows*r^2-(n+c)*r)
      ≤ 15875302 / 1000 := by
    apply (div_le_iff₀ hden0).2
    norm_num at hM
    linarith
  apply (div_lt_iff₀ hlast0).2
  have hsq := pow_le_pow_left₀ (div_nonneg (by linarith) hden0.le) hfrac 2
  linarith

/-- A lower rational endpoint for a negative control at the first band. -/
def rLo : ℚ := 73797534230626759950813 / 10 ^ 30

theorem rLo_le_firstBand : (rLo : ℝ) ≤ 1 / Real.sqrt firstBand := by
  have hx : (0 : ℝ) < firstBand := by norm_num [firstBand]
  have hr : (0 : ℝ) < (rLo : ℝ) := by norm_num [rLo]
  have hm : (rLo : ℝ)^2 * firstBand ≤ 1 := by norm_num [firstBand, rLo]
  rw [le_div_iff₀ (Real.sqrt_pos.2 hx)]
  nlinarith [Real.sq_sqrt hx.le, mul_pow (rLo : ℝ) (Real.sqrt firstBand) 2]

/-- Omit positive terms and divide by one in place of the smaller denominator.
A lower bound for each D in units of 0.001 suffices to detect the printed error. -/
def Row.lowD (w : Row) : ℚ :=
  (Nat.sqrt (w.group.a * 10^6 + 73797534230626759950813 * w.B * 10^6 / 10^30) : ℚ) / 1000

def lowerCheck (w : Row) : Prop := w.lowD ^ 2 ≤ w.group.a + rLo*w.B

instance (w : Row) : Decidable (lowerCheck w) := by unfold lowerCheck; infer_instance

def lowerSq (previous : ℚ) : List Row → ℚ
  | [] => 0
  | w :: ws => w.group.a + rLo*w.B + 2*rLo*w.E*previous + lowerSq (previous+w.lowD) ws

private theorem lowerSq_le (rows : List Row) (hg : ∀ w ∈ rows, good w ∧ lowerCheck w)
    {r a : ℝ} {b : ℚ} (hr : (rLo : ℝ) ≤ r) (ht : r ≤ (rHi : ℝ))
    (hb : 0 ≤ b) (ha : (b : ℝ) ≤ a) : (lowerSq b rows : ℝ) ≤ squared r a rows := by
  have hL : (0 : ℝ) ≤ (rLo : ℝ) := by norm_num [rLo]
  have hr0 := hL.trans hr
  induction rows generalizing a b with
  | nil => simp [lowerSq, squared]
  | cons w ws ih =>
    obtain ⟨hw, hc⟩ := hg w (by simp)
    have hdH : 0 < w.den (rHi : ℝ) := by
      simpa [Row.den] using ((Rat.cast_lt (K := ℝ)).2 hw.1)
    have hd0 : 0 < w.den r := hdH.trans_le (by unfold Row.den; gcongr)
    have hd1 : w.den r ≤ 1 := by unfold Row.den; apply sub_le_self; positivity
    have hA : (w.group.a : ℝ) + (rLo : ℝ)*w.B ≤ w.second r := by
      apply (le_div_iff₀ hd0).2
      calc
        _ ≤ ((w.group.a : ℝ) + (rLo : ℝ)*w.B)*1 := by gcongr
        _ ≤ w.group.a + r*(w.B+r*w.C) := by
          rw [mul_one]
          gcongr
          linarith [mul_nonneg hr0 (Nat.cast_nonneg w.C : (0 : ℝ) ≤ w.C)]
    have hE : (w.E : ℝ) ≤ w.first r := by
      apply (le_div_iff₀ hd0).2
      calc _ ≤ (w.E : ℝ)*1 := by gcongr
           _ ≤ _ := by rw [mul_one]; exact le_add_of_nonneg_right (by positivity)
    have hc' : (w.lowD : ℝ)^2 ≤ (w.group.a : ℝ) + (rLo : ℝ)*w.B := by
      exact_mod_cast hc
    have hD := Real.le_sqrt_of_sq_le (hc'.trans hA)
    have hDq : 0 ≤ w.lowD := by unfold Row.lowD; positivity
    have hb' : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hfirst0 : 0 ≤ w.first r := (Nat.cast_nonneg w.E).trans hE
    have hrec := ih (fun u hu => hg u (by simp [hu])) (a := a + Real.sqrt (w.second r))
      (b := b+w.lowD) (add_nonneg hb hDq) (by push_cast; linarith)
    simp only [lowerSq, squared, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat]
    gcongr

/-- Using the degree order for the LL20 centred norm at the first anchor exceeds
3378. The reviewer's lower bound already follows after discarding the coincidence,
mean-denominator and spectral corrections. -/
theorem LL20_degree_order_lower : 3378 < normValue (1 / Real.sqrt firstBand) LL20_meanRows := by
  have h := lowerSq_le LL20_meanRows (by decide +kernel) (a := 0) (b := 0)
    rLo_le_firstBand firstBand_r_le le_rfl (by simp)
  have hx : (3378:ℝ)^2 < (lowerSq 0 LL20_meanRows : ℝ) := by
    exact_mod_cast (show (3378:ℚ)^2 < lowerSq 0 LL20_meanRows by decide +kernel)
  exact Real.lt_sqrt_of_sq_lt (hx.trans_le h)

theorem LL20_old_numerator {n : ℝ} (hn : 12714 ≤ n) :
    258952464 < (normValue (1 / Real.sqrt firstBand) LL20_meanRows + n)^2 := by
  nlinarith [LL20_degree_order_lower, sq_nonneg (normValue (1 / Real.sqrt firstBand) LL20_meanRows +
    n - (3378+12714))]

end Sarkozy.UpperCapsPaper.StarPivot
