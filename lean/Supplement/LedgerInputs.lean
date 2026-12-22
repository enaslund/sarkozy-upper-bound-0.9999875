module

public import Supplement.RecordInduction
public import Sarkozy.MeanCredit2.Mono
public meta import Lean.Elab.Term
public meta import Lean.Data.Json

/-!
# The scalar inputs to the final joint closing

At the published parameters, physical channel subtotals are supplied as intervals in
`certificates/root_caps/data/closing_inputs.json`. From those enclosures we evaluate the
assignments of §33 and the joint middle and upper mean formulas of §26.6.
The inclusions of the physical subtotals in the source intervals are hypotheses.
-/

@[expose] public section

namespace Sarkozy.RecordInduction.LedgerInputs

open Sarkozy.Certificates Sarkozy.ClassData Sarkozy.MeanCredit2
open Sarkozy.Comparison (PrimitiveLedger)

inductive Channel
  | bracket | firstStage | discount | moment | sym | skew | matching
  | arm | outside | invariant | native | error

def Channel.key : Channel → String
  | .bracket => "B" | .firstStage => "L" | .discount => "D" | .moment => "RI"
  | .sym => "S_other" | .skew => "A_other" | .matching => "T_other"
  | .arm => "x" | .outside => "U" | .invariant => "V" | .native => "native"
  | .error => "mean_error"

open Lean Elab Term in
elab "closingIntervals% " file:term : term => do
  let .lit (.strVal contents) ← elabTerm file (some (mkConst ``String))
    | throwError "expected closing-input JSON"
  let obj ← ofExcept (Json.parse contents >>= Json.getObj?)
  let mut rows : List (String × ℕ × ℕ) := []
  for (key, value) in obj.toList do
    let #[lo, hi] ← ofExcept value.getArr? | throwError "expected two endpoints for {key}"
    let parse (j : Json) : TermElabM ℕ := do
      let [a, b] := (← ofExcept j.getStr?).splitOn "." | throwError "expected decimal"
      unless b.length == 40 do throwError "expected 40 fractional digits for {key}"
      let some n := (a ++ b).toNat? | throwError "invalid digits for {key}"
      return n
    let l ← parse lo
    let h ← parse hi
    unless l ≤ h do throwError "reversed endpoints for {key}"
    rows := (key, l, h) :: rows
  return toExpr rows

/-- The public file uses a common denominator of `10^40`. Its variance entry belongs to
the display of the discount breakdown and is already included in total discount `D`. -/
def rows : List (String × ℕ × ℕ) := closingIntervals%
  (include_str ".."/".."/"certificates"/"root_caps"/"data"/"closing_inputs.json")

def limits (k : Channel) : Interval :=
  let p := (rows.lookup k.key).getD (0, 0)
  ⟨(p.1 : ℚ) / 10 ^ 40, (p.2 : ℚ) / 10 ^ 40⟩

theorem everyChannelPresent (k : Channel) : (rows.lookup k.key).isSome := by
  cases k <;> decide +kernel

/-- The physical source obligations for the scalar closing. -/
def Enclosed (d : Channel → ℝ) : Prop := ∀ k, (limits k).Contains (d k)

theorem lower {d : Channel → ℝ} (h : Enclosed d) (k : Channel) (q : ℚ)
    (hq : q ≤ (limits k).lo) : (q : ℝ) ≤ d k :=
  (show (q : ℝ) ≤ (limits k).lo by exact_mod_cast hq).trans (h k).1

theorem upper {d : Channel → ℝ} (h : Enclosed d) (k : Channel) (q : ℚ)
    (hq : (limits k).hi ≤ q) : d k ≤ (q : ℝ) :=
  (h k).2.trans (by exact_mod_cast hq)

def symUpper : ℚ := 0.0087191863880
def skewUpper : ℚ := 0.0028685652556

noncomputable def side (d : Channel → ℝ) : ℝ := (sigmaQ : ℝ) * d .arm

noncomputable def outsideShare (d : Channel → ℝ) : ℝ := rH * d .outside

noncomputable def etaFactor (d : Channel → ℝ) : ℝ := bgVal aEta eta0 8 (d .outside) (d .invariant)
noncomputable def zetaFactor (d : Channel → ℝ) : ℝ := bgVal aZeta zeta0 8 (d .outside) (d .invariant)
noncomputable def rhoFactor (d : Channel → ℝ) : ℝ := bgVal aRho 1 10 (d .outside) (d .invariant)

noncomputable def ledger (d : Channel → ℝ) : PrimitiveLedger where
  B := d .bracket
  L₀ := d .firstStage
  S := d .sym + symUpper
  A := d .skew + skewUpper
  T := d .matching + symUpper + skewUpper
  D := d .discount
  m₁ := 1 + d .native - d .error
  R_I := d .moment
  deltaAlpha := d .arm ^ 2 / (16 * (hStar : ℝ) ^ 2) *
    ((Real.exp (outsideShare d) - 1 - outsideShare d) / outsideShare d ^ 2)
  deltaMatching := d .arm ^ 2 / 128 * etaFactor d
  deltaOdd := d .arm * (side d + side d ^ 3 / 6 + side d ^ 5 / 120) * zetaFactor d / 64
  deltaEven := (side d ^ 2 / 2 + side d ^ 4 / 24 + side d ^ 6 / 720) * rhoFactor d / 64
  deltaUpper := ((Real.exp symUpper * Real.cosh skewUpper - 1) *
      (Real.cosh (side d) * rhoFactor d + d .arm * Real.sinh (side d) * zetaFactor d) +
    Real.exp symUpper * Real.sinh skewUpper *
      (Real.sinh (side d) * rhoFactor d + d .arm * Real.cosh (side d) * zetaFactor d)) / 64
  upperError := d .error * (Real.exp ((symUpper : ℝ) + skewUpper) - 1) / 64

/-- The four booked middle credits coincide with the completed series
of `MeanCredit2.hasSum_mLift` for these same resource totals. -/
theorem middle_eq (d : Channel → ℝ) :
    meanValue (d .arm) (outsideShare d) (side d) (d .outside) (d .invariant) =
      64 * ((ledger d).deltaAlpha + (ledger d).deltaMatching +
        (ledger d).deltaOdd + (ledger d).deltaEven) := by
  unfold meanValue ledger etaFactor zetaFactor rhoFactor
  ring

/-- Identification of the four ledger fields with the sum of the paper's
lettered coefficients, for every resource vector in the public intervals. -/
theorem hasSum_middle {C : Type} [Fintype C] {d : Channel → ℝ} (h : Enclosed d)
    (X : MLetter ⊕ C → ℝ) (hX : ∀ l, X (.inl l) =
      mTot (d .arm) 0 0 (d .invariant) (d .outside - d .invariant) l) :
    HasSum (fun deg => mLift deg * ∏ l, X l ^ deg l / (deg l).factorial)
      (64 * ((ledger d).deltaAlpha + (ledger d).deltaMatching +
        (ledger d).deltaOdd + (ledger d).deltaEven)) := by
  have hv0 := (h .invariant).nonneg (by decide +kernel)
  have hu0 := (h .outside).pos (by decide +kernel)
  have hvu : d .invariant ≤ d .outside :=
    (upper h .invariant 0.86439 (by decide +kernel)).trans
      (lower h .outside 0.86439 (by decide +kernel))
  have hr : 0 < rH := by norm_num [rH, rhoHq]
  rw [← middle_eq]
  exact hasSum_mLift _ _ _ hv0 hvu (mul_pos hr hu0).ne' X hX

private def xLo : ℚ := 0.432067118773313749
private def uLo : ℚ := 0.864403640207227429
private def vLo : ℚ := 0.864379427366884235
private def yLo : ℚ := sigmaQ * xLo
private def wLo : ℚ := uLo / (1 + rhoHq)
private def eULo : ℚ := 2.37359015008542670

private theorem exp_uLo : (eULo : ℝ) ≤ Real.exp (uLo : ℝ) :=
  le_exp_of_ps (by decide +kernel) (by decide +kernel) (n := 24) (by decide)
    (by decide +kernel)

private theorem lower_bg (a : ℕ → ℚ) (a₀ : ℚ) (J : ℕ) (h₀ : 0 ≤ a₀)
    (ha : ∀ j ≤ J, (a₀ : ℝ) ≤ (a j : ℝ)) {U V : ℝ}
    (hu : (uLo : ℝ) ≤ U) (hv : (vLo : ℝ) ≤ V) :
    (bgQ a a₀ J eULo vLo : ℝ) ≤ bgVal (fun j => (a j : ℝ)) a₀ J U V := by
  refine le_trans ?_ (bgVal_mono (fun j => (a j : ℝ)) (a₀ : ℝ) J (by exact_mod_cast h₀) ha hu (by norm_num [vLo]) hv)
  rw [cast_bgQ, bgVal]
  exact add_le_add (mul_le_mul_of_nonneg_left exp_uLo (show (0 : ℝ) ≤ a₀ by exact_mod_cast h₀)) le_rfl

private theorem factorBounds {d : Channel → ℝ} (h : Enclosed d) :
    9.11211699987782 ≤ etaFactor d ∧ 6.14691912628022 ≤ zetaFactor d ∧
    3.65338402652466 ≤ rhoFactor d := by
  have hu := lower h .outside uLo (by decide +kernel)
  have hv := lower h .invariant vLo (by decide +kernel)
  refine ⟨?_, ?_, ?_⟩
  · apply le_trans _ (lower_bg (fun j => etaQ (j + 2)) eta0 8 (by decide +kernel) aEta_ge hu hv)
    have hq : (9.11211699987782 : ℚ) ≤ bgQ (fun j => etaQ (j + 2)) eta0 8 eULo vLo := by decide +kernel
    have hh := Rat.cast_le (K := ℝ) |>.mpr hq
    simp only [Rat.cast_ofScientific] at hh
    exact hh
  · apply le_trans _ (lower_bg (fun j => zetaQ (j + 1)) zeta0 8 (by decide +kernel) aZeta_ge hu hv)
    have hq : (6.14691912628022 : ℚ) ≤ bgQ (fun j => zetaQ (j + 1)) zeta0 8 eULo vLo := by decide +kernel
    have hh := Rat.cast_le (K := ℝ) |>.mpr hq
    simp only [Rat.cast_ofScientific] at hh
    exact hh
  · have hb := lower_bg (fun j => rhoQ ^ j) 1 10 (by decide) (fun j _ => by
        simpa [aRho] using aRho_ge j) hu hv
    have hq : (3.65338402652466 : ℚ) ≤ bgQ (fun j => rhoQ ^ j) 1 10 eULo vLo := by decide +kernel
    have hh := Rat.cast_le (K := ℝ) |>.mpr hq
    simp only [Rat.cast_ofScientific] at hh
    refine hh.trans ?_
    change _ ≤ bgVal (fun j => (rhoQ : ℝ) ^ j) 1 10 _ _
    simpa only [Rat.cast_one, Rat.cast_pow] using hb

private theorem phiBound {d : Channel → ℝ} (h : Enclosed d) :
    0.68131347473132 ≤
      (Real.exp (outsideShare d) - 1 - outsideShare d) / outsideShare d ^ 2 := by
  have hw : (wLo : ℝ) ≤ outsideShare d := by
    have hu := lower h .outside uLo (by decide +kernel)
    have hr : 0 ≤ rH := by norm_num [rH, rhoHq]
    unfold outsideShare
    convert mul_le_mul_of_nonneg_left hu hr using 1
    norm_num [wLo, rH, uLo, rhoHq]
  have hwpos : (0 : ℝ) < wLo := by norm_num [wLo, uLo, rhoHq]
  refine le_trans ?_ (phi_mono hwpos hw)
  apply (le_div_iff₀ (sq_pos_of_pos hwpos)).mpr
  have he := le_exp_of_ps (q := wLo) (lo := 2.37221323459334565) (by decide +kernel)
    (by decide +kernel) (n := 24) (by decide) (by decide +kernel)
  norm_num [wLo, uLo, rhoHq] at *
  linarith



/-- Lower enclosures for the hyperbolic functions obtained from the same
two-sided enclosure for the exponential and its reciprocal. -/
private theorem hypLower (q lo hi c s : ℚ) (hpos : 0 < lo)
    (hl : (lo : ℝ) ≤ Real.exp (q : ℝ)) (hu : Real.exp (q : ℝ) ≤ (hi : ℝ))
    (hc : c ≤ (lo + 1 / hi) / 2) (hs : s ≤ (lo - 1 / lo) / 2) :
    (c : ℝ) ≤ Real.cosh (q : ℝ) ∧ (s : ℝ) ≤ Real.sinh (q : ℝ) := by
  have hl' := one_div_le_one_div_of_le (Real.exp_pos _) hu
  have hu' := one_div_le_one_div_of_le (show 0 < (lo : ℝ) by exact_mod_cast hpos) hl
  rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg, ← one_div]
  constructor
  · have hc' : (c : ℝ) ≤ ((lo : ℝ) + 1 / (hi : ℝ)) / 2 := by exact_mod_cast hc
    linarith
  · have hs' : (s : ℝ) ≤ ((lo : ℝ) - 1 / (lo : ℝ)) / 2 := by exact_mod_cast hs
    linarith

private theorem expSE : (1.008757309213086 : ℝ) ≤ Real.exp symUpper := by
  have h := le_exp_of_ps (q := symUpper) (lo := 1.008757309213086)
    (by decide +kernel) (by decide +kernel) (n := 12) (by decide) (by decide +kernel)
  simpa only [Rat.cast_ofScientific] using h

private theorem upperHyp :
    1.000004114336134 ≤ Real.cosh skewUpper ∧ 0.002868569189679 ≤ Real.sinh skewUpper := by
  have h := hypLower skewUpper 1.002872683525813590 1.002872683525813591
    1.000004114336134 0.002868569189679 (by decide +kernel)
    (le_exp_of_ps (by decide +kernel) (by decide +kernel) (n := 12) (by decide) (by decide +kernel))
    (exp_le_of_ps (by decide +kernel) (by decide +kernel) (n := 12) (by decide) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)
  simpa only [Rat.cast_ofScientific] using h

private theorem sideBounds {d : Channel → ℝ} (h : Enclosed d) :
    (yLo : ℝ) ≤ side d ∧ 1.013809699146572 ≤ Real.cosh (side d) ∧
      0.166763623382507 ≤ Real.sinh (side d) := by
  have hx := lower h .arm xLo (by decide +kernel)
  have hy : (yLo : ℝ) ≤ side d := by
    unfold yLo side
    rw [Rat.cast_mul]
    exact mul_le_mul_of_nonneg_left hx (by norm_num [sigmaQ])
  have hh := hypLower yLo 1.1805733225290798550 1.1805733225290798552
    1.013809699146572 0.166763623382507 (by decide +kernel)
    (le_exp_of_ps (by decide +kernel) (by decide +kernel) (n := 20) (by decide) (by decide +kernel))
    (exp_le_of_ps (by decide +kernel) (by decide +kernel) (n := 20) (by decide) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)
  have hy0 : 0 ≤ (yLo : ℝ) := by norm_num [yLo, sigmaQ, xLo]
  have hc : Real.cosh (yLo : ℝ) ≤ Real.cosh (side d) := Real.cosh_le_cosh.mpr (by simpa only [abs_of_nonneg hy0, abs_of_nonneg (hy0.trans hy)]
    using hy)
  simpa only [Rat.cast_ofScientific] using
    And.intro hy (And.intro (hh.1.trans hc) (hh.2.trans (Real.sinh_le_sinh.mpr hy)))

private theorem errorBound {d : Channel → ℝ} (h : Enclosed d) :
    (ledger d).upperError ≤ 0.000000070807 := by
  have herr := upper h .error 0.00038880920877 (by decide +kernel)
  have hexp := exp_le_of_ps (q := symUpper + skewUpper) (hi := 1.011655149717)
    (by decide +kernel) (by decide +kernel) (n := 12) (by decide) (by decide +kernel)
  rw [Rat.cast_add] at hexp
  have hnon : 0 ≤ Real.exp ((symUpper : ℝ) + skewUpper) - 1 := by
    rw [sub_nonneg, Real.one_le_exp_iff]
    norm_num [symUpper, skewUpper]
  change d .error * (Real.exp _ - 1) / 64 ≤ _
  have hp := mul_le_mul herr (sub_le_sub_right hexp 1) hnon (by norm_num)
  norm_num at hp
  linarith

/-- Every outward primitive inequality for the actual formulas follows from the
public source intervals. All occurrences of the finite upper prices use the
same two exact assignments. -/
theorem ledger_bounds {d : Channel → ℝ} (h : Enclosed d) : (ledger d).Bounds := by
  have hx := lower h .arm xLo (by decide +kernel)
  obtain ⟨hy, hcy, hsy⟩ := sideBounds h
  obtain ⟨hE, hZ, hR⟩ := factorBounds h
  have hphi := phiBound h
  obtain ⟨hca, hsa⟩ := upperHyp
  have hce : 0.0087614595797337 ≤ Real.exp symUpper * Real.cosh skewUpper - 1 := by
    have he := mul_le_mul expSE hca (by norm_num) (Real.exp_pos _).le
    linarith
  have hco : 0.0028936901370721 ≤ Real.exp symUpper * Real.sinh skewUpper := by
    have he := mul_le_mul expSE hsa (by norm_num) (Real.exp_pos _).le
    linarith
  have hx0 : (0 : ℝ) ≤ xLo := by norm_num [xLo]
  have hy0 : (0 : ℝ) ≤ yLo := by norm_num [yLo, sigmaQ, xLo]
  have hx' : 0 ≤ d .arm := hx0.trans hx
  have hy' : 0 ≤ side d := hy0.trans hy
  have hsy' : 0 ≤ Real.sinh (side d) := Real.sinh_nonneg_iff.mpr hy'
  constructor
  · simpa only [ledger, Rat.cast_zero] using lower h .bracket 0 (by decide +kernel)
  · simpa only [ledger, Rat.cast_ofScientific] using upper h .bracket 2.373803797078 (by decide +kernel)
  · simpa only [ledger, Rat.cast_ofScientific] using upper h .firstStage 0.000507024733 (by decide +kernel)
  · have hs := lower h .sym 0 (by decide +kernel)
    change 0 ≤ d .sym + (symUpper : ℝ)
    norm_num [symUpper] at hs ⊢
    linarith
  · have hs := upper h .sym 0.000262727347 (by decide +kernel)
    change d .sym + (symUpper : ℝ) ≤ _
    norm_num [symUpper] at hs ⊢
    linarith
  · have ha := lower h .skew 0 (by decide +kernel)
    change 0 ≤ d .skew + (skewUpper : ℝ)
    norm_num [skewUpper] at ha ⊢
    linarith
  · have ha := upper h .skew 0.9823773239294 (by decide +kernel)
    change d .skew + (skewUpper : ℝ) ≤ _
    norm_num [skewUpper] at ha ⊢
    linarith
  · have ht := upper h .matching 0.5990063743424 (by decide +kernel)
    change d .matching + (symUpper : ℝ) + (skewUpper : ℝ) ≤ _
    norm_num [symUpper, skewUpper] at ht ⊢
    linarith
  · simpa only [ledger, Rat.cast_ofScientific] using lower h .discount 0.495667577473 (by decide +kernel)
  · have hn := lower h .native 0.5299149294568 (by decide +kernel)
    have he := upper h .error 0.00038880920877 (by decide +kernel)
    change _ ≤ 1 + d .native - d .error
    norm_num at hn he ⊢
    linarith
  · simpa only [ledger, Rat.cast_zero] using lower h .moment 0 (by decide +kernel)
  · simpa only [ledger, Rat.cast_ofScientific] using upper h .moment 1.252937308029 (by decide +kernel)
  · calc _ ≤ (xLo : ℝ) ^ 2 / (16 * (hStar : ℝ) ^ 2) * 0.68131347473132 := by
             norm_num [xLo, hStar]
         _ ≤ (ledger d).deltaAlpha := by
             change _ ≤ _ * _
             gcongr
  · calc _ ≤ (xLo : ℝ) ^ 2 / 128 * 9.11211699987782 := by norm_num [xLo]
         _ ≤ (ledger d).deltaMatching := by
             change _ ≤ _ * _
             gcongr
  · calc _ ≤ (xLo : ℝ) * ((yLo : ℝ) + yLo ^ 3 / 6 + yLo ^ 5 / 120) * 6.14691912628022 / 64 := by
             norm_num [xLo, yLo, sigmaQ]
         _ ≤ (ledger d).deltaOdd := by
             change _ ≤ _ / 64
             gcongr
  · calc _ ≤ ((yLo : ℝ) ^ 2 / 2 + yLo ^ 4 / 24 + yLo ^ 6 / 720) * 3.65338402652466 / 64 := by
             norm_num [yLo, sigmaQ, xLo]
         _ ≤ (ledger d).deltaEven := by
             change _ ≤ _ / 64
             gcongr
  · calc _ ≤ (0.0087614595797337 *
              (1.013809699146572 * 3.65338402652466 + (xLo : ℝ) * 0.166763623382507 * 6.14691912628022) +
              0.0028936901370721 *
              (0.166763623382507 * 3.65338402652466 + (xLo : ℝ) * 1.013809699146572 * 6.14691912628022)) / 64 := by
             norm_num [xLo]
         _ ≤ (ledger d).deltaUpper := by
             change _ ≤ _ / 64
             gcongr
  · exact errorBound h

/-- The source enclosure is inhabited. Choosing all lower endpoints supplies
an exact rational example of the assembled ledger. -/
theorem lower_endpoints_enclosed : Enclosed (fun k => ((limits k).lo : ℝ)) := by
  intro k
  refine ⟨le_rfl, ?_⟩
  exact Rat.cast_le.mpr (show (limits k).lo ≤ (limits k).hi by cases k <;> decide +kernel)

/-- The joint number at the paper's density exponent, directly from the supplied
resource enclosures and the positive-completion formulas. -/
theorem jointTheta_lt_cap {d : Channel → ℝ} (h : Enclosed d) :
    Comparison.jointTheta 6 (ledger d).L₀ (ledger d).J (wrapCost (ledger d))
      (ledger d).jointConstant < closingCap :=
  RecordInduction.jointTheta_lt_cap _ (ledger_bounds h)

end Sarkozy.RecordInduction.LedgerInputs
