module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic
public meta import Lean.Elab.Term
public meta import Lean.Data.Json

/-!
# Pricing the historical nonstar integer sums

Each input row contains an anchor, witness size, two parity sums, and the numerator and
denominator of the published coefficient. The elaborator imports these integers verbatim.
The inequalities are checked by kernel reduction. The separate partition checker supplies
the identity of the two parity sums with the exhaustive leaf enumeration.
-/

@[expose] public section

namespace Sarkozy.UpperCapsPaper.HistoricalSums

structure Entry where
  anchor : ℕ
  size : ℕ
  evenSum : ℕ
  oddSum : ℕ
  numerator : ℕ
  denominator : ℕ
  deriving Inhabited, DecidableEq

open Lean Elab Term in
elab "historicalSums% " cut:str "," sums:term "," bounds:term : term => do
  let readJson (t : TSyntax `term) : TermElabM Json := do
    let .lit (.strVal s) ← elabTerm t (some (mkConst ``String))
      | throwError "Expected a JSON string"
    ofExcept (Json.parse s)
  let rows ← ofExcept ((← readJson sums).getObjVal? "tables" >>= Json.getArr?)
  let caps ← ofExcept ((← readJson bounds).getObjVal? cut.getString >>= Json.getArr?)
  unless rows.size == 19 && caps.size == 19 do throwError "Expected 19 anchors"
  let mut entries : Array Expr := #[]
  for (r, c) in rows.zip caps do
    let ss ← ofExcept r.getArr?
    let cs ← ofExcept c.getArr?
    unless ss.size == 3 && cs.size == 4 do throwError "Malformed anchor"
    let q ← ofExcept cs[0]!.getNat?
    for i in [:3] do
      let pair ← ofExcept ss[i]!.getArr?
      unless pair.size == 2 do throwError "Expected two parity sums"
      let some even := (← ofExcept pair[0]!.getStr?).toNat? | throwError "Invalid even sum"
      let some odd := (← ofExcept pair[1]!.getStr?).toNat? | throwError "Invalid odd sum"
      let [whole, frac] := (← ofExcept cs[i+1]!.getStr?).splitOn "."
        | throwError "Invalid decimal bound"
      let some num := (whole ++ frac).toNat? | throwError "Invalid numerator"
      entries := entries.push (mkAppN (mkConst ``Entry.mk) #[toExpr q, toExpr (i+2), toExpr even,
        toExpr odd, toExpr num, toExpr (10 ^ frac.length : Nat)])
  return ← Meta.mkListLit (mkConst ``Entry) entries.toList

def ll20 : List Entry := historicalSums% "LL20",
  (include_str ".."/".."/".."/"certificates"/"root_caps"/"data"/"LL20_sums.json"),
  (include_str ".."/".."/".."/"certificates"/"root_caps"/"data"/"anchors.json")

def ll22 : List Entry := historicalSums% "LL22",
  (include_str ".."/".."/".."/"certificates"/"root_caps"/"data"/"LL22_sums.json"),
  (include_str ".."/".."/".."/"certificates"/"root_caps"/"data"/"anchors.json")

def scale : ℕ := 2 ^ 256

def rUpper (q : ℕ) : ℕ := (scale ^ 2 / q).sqrt + 1

def sqrtTwoUpper : ℕ := (2 * scale ^ 2).sqrt + 1

/-- A 256-bit dyadic enclosure for the graded count error at internal degree 8 or 10. -/
def errUpper (q d : ℕ) : ℕ :=
  ((d - 3) * 2 ^ (d - 1) + 2) * rUpper q +
    ((2 ^ (d - 1) - 1 + 36 * 2 ^ d) * scale + q - 1) / q

/-- Cross-multiplied final coefficient bound, including both row-density factors and all
witness-denominator factors. The numerators of the sums use the historical 48-bit scale. -/
def priceCheck (n₈ n₁₀ : ℕ) (e : Entry) : Bool :=
  let d := scale
  let a := errUpper e.anchor 8
  let b := errUpper e.anchor 10
  let lhs := (d * e.evenSum + sqrtTwoUpper * e.oddSum) *
    (d + a) ^ (2 * n₈) * (d + b) ^ (2 * n₁₀) * d ^ e.size
  let rhs := d * 2 ^ (96 * (36 - e.size)) *
    (d - a) ^ (2 * n₈) * (d - b) ^ (2 * n₁₀ + e.size)
  decide (0 < e.anchor ∧ 2 ≤ e.size ∧ e.size ≤ 4 ∧ 0 < e.denominator ∧
    scale ^ 2 ≤ e.anchor * rUpper e.anchor ^ 2 ∧ 2 * scale ^ 2 ≤ sqrtTwoUpper ^ 2 ∧
    642 * rUpper e.anchor * e.anchor + 9343 * scale ≤ a * e.anchor ∧
    3586 * rUpper e.anchor * e.anchor + 37375 * scale ≤ b * e.anchor ∧
    a < d ∧ b < d ∧ lhs * e.denominator ≤ e.numerator * rhs)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem ll20_checks : ll20.length = 57 ∧ ll20.all (priceCheck 12 24) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem ll22_checks : ll22.length = 57 ∧ ll22.all (priceCheck 0 36) = true := by decide +kernel

/-- Corollary 16.11 after collecting the leaves with a fixed witness size by the parity
of their power of √2. The two vertex counts refer to internal degrees 8 and 10. -/
noncomputable def coefficient (n₈ n₁₀ : ℕ) (e : Entry) : ℝ :=
  let r := 1 / Real.sqrt (e.anchor : ℝ)
  let a := 642 * r + 9343 / e.anchor
  let b := 3586 * r + 37375 / e.anchor
  ((e.evenSum + Real.sqrt 2 * e.oddSum) * (1 + a) ^ (2 * n₈) * (1 + b) ^ (2 * n₁₀)) /
    (2 ^ (96 * (36 - e.size)) * (1 - a) ^ (2 * n₈) * (1 - b) ^ (2 * n₁₀ + e.size))

private theorem err_le (q d r R a u v : ℝ) (hq : 0 < q)
    (hr : d * r ≤ R) (hu : 0 ≤ u) (h : u * R * q + v * d ≤ a * q) :
    d * (u * r + v / q) ≤ a := by
  apply (mul_le_mul_iff_of_pos_right hq).mp
  calc d * (u * r + v / q) * q = u * (d * r) * q + v * d := by field_simp
       _ ≤ u * R * q + v * d := by gcongr
       _ ≤ a * q := h

set_option maxRecDepth 4000 in
/-- Soundness of the integer check for the physical coefficient, including both the
full-row density price and the worst-degree denominators. -/
theorem priceCheck_sound {n₈ n₁₀ : ℕ} {e : Entry} (h : priceCheck n₈ n₁₀ e = true) :
    coefficient n₈ n₁₀ e ≤ (e.numerator : ℝ) / e.denominator := by
  simp only [priceCheck, decide_eq_true_eq] at h
  obtain ⟨hq, _, _, hden, hr, hs, ha, hb, hl₈, hl₁₀, hcross⟩ := h
  let d := (scale : ℝ)
  let R := (rUpper e.anchor : ℝ)
  let S := (sqrtTwoUpper : ℝ)
  let A := (errUpper e.anchor 8 : ℝ)
  let B := (errUpper e.anchor 10 : ℝ)
  let q := (e.anchor : ℝ)
  let r := 1 / Real.sqrt q
  let a := 642 * r + 9343 / q
  let b := 3586 * r + 37375 / q
  have hd : 0 < d := by norm_num [d, scale]
  have hq' : 0 < q := by dsimp only [q]; exact_mod_cast hq
  have hR : 0 ≤ R := by positivity
  have hS : 0 ≤ S := by positivity
  have hR' : d ^ 2 ≤ q * R ^ 2 := by dsimp only [d, q, R]; exact_mod_cast hr
  have hsqrt : d * r ≤ R := by
    change d * (1 / √q) ≤ R
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (Real.sqrt_pos.mpr hq')]
    apply (sq_le_sq₀ hd.le (mul_nonneg hR (Real.sqrt_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt hq'.le, mul_comm]
    exact hR'
  have hsqrt2 : d * Real.sqrt 2 ≤ S := by
    apply (sq_le_sq₀ (mul_nonneg hd.le (Real.sqrt_nonneg _)) hS).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
    dsimp only [d, S]
    exact_mod_cast hs
  have ha' : d * a ≤ A := err_le q d r R A 642 9343 hq' hsqrt (by norm_num)
    (by dsimp only [q, R, d, A]; exact_mod_cast ha)
  have hb' : d * b ≤ B := err_le q d r R B 3586 37375 hq' hsqrt (by norm_num)
    (by dsimp only [q, R, d, B]; exact_mod_cast hb)
  have hA : A < d := by dsimp only [A, d]; exact_mod_cast hl₈
  have hB : B < d := by dsimp only [B, d]; exact_mod_cast hl₁₀
  have ha₀ : 0 ≤ a := by dsimp [a, r]; positivity
  have hb₀ : 0 ≤ b := by dsimp [b, r]; positivity
  have ha₁ : 0 < 1 - a := by
    apply sub_pos.mpr
    apply (mul_lt_mul_iff_right₀ hd).mp
    simpa only [mul_one] using ha'.trans_lt hA
  have hb₁ : 0 < 1 - b := by
    apply sub_pos.mpr
    apply (mul_lt_mul_iff_right₀ hd).mp
    simpa only [mul_one] using hb'.trans_lt hB
  have hden' : 0 < (e.denominator : ℝ) := by exact_mod_cast hden
  have hcheck :
      (d * e.evenSum + S * e.oddSum) * (d+A)^(2*n₈) * (d+B)^(2*n₁₀) * d^e.size * e.denominator ≤
      e.numerator * (d * 2^(96*(36-e.size)) * (d-A)^(2*n₈) * (d-B)^(2*n₁₀+e.size)) := by
    have hc := (Nat.cast_le (α := ℝ)).mpr hcross
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_sub hl₈.le, Nat.cast_sub hl₁₀.le] at hc
    exact hc
  have hplus₈ : d * (1+a) ≤ d+A := by linarith only [ha']
  have hplus₁₀ : d * (1+b) ≤ d+B := by linarith only [hb']
  have hminus₈ : d-A ≤ d * (1-a) := by linarith only [ha']
  have hminus₁₀ : d-B ≤ d * (1-b) := by linarith only [hb']
  have hpar : d * ((e.evenSum : ℝ) + Real.sqrt 2 * e.oddSum) ≤
      d * e.evenSum + S * e.oddSum := by
    rw [mul_add, ← mul_assoc]
    gcongr
  have hnum₀ : 0 ≤ (e.evenSum : ℝ) + Real.sqrt 2 * e.oddSum := by positivity
  have hfull :
      (d * (e.evenSum + Real.sqrt 2 * e.oddSum)) *
        (d*(1+a))^(2*n₈) * (d*(1+b))^(2*n₁₀) * d^e.size * e.denominator ≤
      e.numerator * (d * 2^(96*(36-e.size)) * (d*(1-a))^(2*n₈) * (d*(1-b))^(2*n₁₀+e.size)) := by
    calc _ ≤ (d * e.evenSum + S * e.oddSum) * (d+A)^(2*n₈) * (d+B)^(2*n₁₀) * d^e.size * e.denominator := by
           gcongr
         _ ≤ _ := hcheck
         _ ≤ _ := by
           gcongr
  change ((e.evenSum + Real.sqrt 2 * e.oddSum) * (1+a)^(2*n₈) * (1+b)^(2*n₁₀)) /
    (2^(96*(36-e.size)) * (1-a)^(2*n₈) * (1-b)^(2*n₁₀+e.size)) ≤ _
  apply (div_le_div_iff₀ (by positivity) hden').mpr
  apply (mul_le_mul_iff_right₀ (show 0 < d * d^(2*n₈) * d^(2*n₁₀) * d^e.size by positivity)).mp
  simp only [mul_pow, pow_add] at hfull ⊢
  linarith only [hfull]

theorem ll20_coefficient_le (e : Entry) (he : e ∈ ll20) :
    coefficient 12 24 e ≤ (e.numerator : ℝ) / e.denominator :=
  priceCheck_sound (List.all_eq_true.mp ll20_checks.2 e he)

theorem ll22_coefficient_le (e : Entry) (he : e ∈ ll22) :
    coefficient 0 36 e ≤ (e.numerator : ℝ) / e.denominator :=
  priceCheck_sound (List.all_eq_true.mp ll22_checks.2 e he)

end Sarkozy.UpperCapsPaper.HistoricalSums
