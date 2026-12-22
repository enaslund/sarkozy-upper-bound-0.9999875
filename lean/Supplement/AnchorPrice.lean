module

public import Supplement.AnchorPriceWeights
public import Sarkozy.UpperCapsPaper.HistoricalLL22
public meta import Lean.Elab.Term
public meta import Lean.Data.Json

/-! Kernel verification of the 48-bit vertex-price bases in the two original factor files. -/

@[expose] public section

namespace Sarkozy.Supplement.AnchorPrice

open Finset Sarkozy.Labellings Sarkozy.Extraction Sarkozy.ExtractionK
open Sarkozy.UpperCapsPaper Sarkozy.UpperCapsPaper.HistoricalSums

/-- The two 21-element arrays are the occupied bands of a historical factor row. -/
structure Basis where
  anchor : ℕ
  ordinary : List ℕ
  covered : List ℕ
  deriving Inhabited, DecidableEq

def Basis.base (a : Basis) (cover : Bool) (s : ℕ) : ℕ :=
  (if cover then a.covered else a.ordinary)[s]?.getD 0

open Lean Elab Term in
elab "historicalBases% " cut:str "," file:term "," anchors:term : term => do
  let literal (t : TSyntax `term) : TermElabM String := do
    let .lit (.strVal s) ← elabTerm t (some (mkConst ``String))
      | throwError "expected a file literal"
    return s
  let ns ← ((← literal file).splitToList Char.isWhitespace |>.filter (!·.isEmpty)).mapM fun x => do
    let some n := x.toNat? | throwError "invalid factor-file integer"
    return n
  let some (19 :: 36 :: 20 :: _ :: data) := some ns | throwError "invalid factor header"
  let data := data.toArray
  unless data.size == 19*161 do throwError "invalid factor payload length"
  let json ← ofExcept (Json.parse (← literal anchors))
  let rows ← ofExcept (json.getObjVal? cut.getString >>= Json.getArr?)
  unless rows.size == 19 do throwError "expected 19 anchors"
  let mut out := #[]
  for j in [:19] do
    let r ← ofExcept (rows[j]!.getArr?)
    let q ← ofExcept r[0]!.getNat?
    let start := j*161
    unless data[start]! == j do throwError "invalid factor row index"
    let row := data.extract (start+1) (start+161)
    unless (row.extract 21 80 ++ row.extract 101 160).all (· == 0) do
      throwError "unexpected base outside the ordinary and covered bands"
    out := out.push (mkAppN (mkConst ``Basis.mk) #[toExpr q, toExpr (row.extract 0 21).toList,
      toExpr (row.extract 80 101).toList])
  return ← Meta.mkListLit (mkConst ``Basis) out.toList

def ll20Bases : List Basis := historicalBases% "LL20",
  (include_str ".."/".."/"certificates"/"root_caps"/"data"/"LL20_factors.txt"),
  (include_str ".."/".."/"certificates"/"root_caps"/"data"/"anchors.json")

def ll22Bases : List Basis := historicalBases% "LL22",
  (include_str ".."/".."/"certificates"/"root_caps"/"data"/"LL22_factors.txt"),
  (include_str ".."/".."/"certificates"/"root_caps"/"data"/"anchors.json")

def factors : Cut → List Basis
  | .ll20 => ll20Bases | .ll22 => ll22Bases

/-- The same 19 anchors, in the same order as the three parity entries for each anchor. -/
theorem anchors_match (c : Cut) :
    (factors c).length = 19 ∧
    (factors c).flatMap (fun a => List.replicate 3 a.anchor) =
      (match c with | .ll20 => ll20 | .ll22 => ll22).map Entry.anchor := by
  cases c <;> decide +kernel

def basisAt (c : Cut) (j : Fin 19) : Basis := (factors c).getD j default

theorem basisAt_mem (c : Cut) (j : Fin 19) : basisAt c j ∈ factors c := by
  unfold basisAt
  rw [List.getD_eq_getElem _ _ (by rw [(anchors_match c).1]; exact j.isLt)]
  exact List.getElem_mem ..

theorem basisAt_anchor (c : Cut) : ∀ j : Fin 19, ((basisAt c j).anchor : ℚ) = (ll20Row j).1 := by
  cases c <;> decide +kernel

def excluded (cover : Bool) : ℕ := if cover then 72 else 36

private def rationalError (q s m : ℕ) : ℚ :=
  (if s = 0 then 0 else ((s : ℚ)-3)*2^(s-1)+2) * (rUpper q / (scale : ℚ)) +
    ((if s = 0 then 0 else 2^(s-1)-1) + 2^s*(m : ℚ)) / q

private def factorUpper (c : Cut) (q : ℕ) (cover : Bool) (s : ℕ) : ℚ :=
  (1 + rationalError q s (excluded cover) + (2^s * (twiceMaximum c cover s : ℚ)/2)/q) /
    (1 - rationalError q 10 36)

private def check (c : Cut) (a : Basis) : Bool :=
  decide (0 < a.anchor ∧ scale^2 ≤ a.anchor * rUpper a.anchor ^ 2 ∧
    rationalError a.anchor 10 36 < 1 ∧ ∀ (cover : Bool) (s : Fin 21),
      factorUpper c a.anchor cover s ≤ ((a.base cover s : ℚ)/2^48)^2)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem checks (c : Cut) : (factors c).all (check c) = true := by
  cases c <;> decide +kernel

private theorem inverse_sqrt_le {q : ℕ} (hq : 0 < q)
    (hr : scale^2 ≤ q * rUpper q ^ 2) :
    (Real.sqrt (q : ℝ))⁻¹ ≤ (rUpper q : ℝ) / scale := by
  have hd : (0 : ℝ) < scale := by norm_num [scale]
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [le_div_iff₀ hd, ← div_eq_inv_mul, div_le_iff₀ (Real.sqrt_pos.mpr hq')]
  apply (sq_le_sq₀ hd.le (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt hq'.le, mul_comm]
  exact_mod_cast hr

private theorem graded_le {q : ℕ} (hq : 0 < q) (hr : scale^2 ≤ q * rUpper q ^ 2) (s m : ℕ) :
    grGraded q s m ≤ (rationalError q s m : ℝ) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [gp_grGraded_eq hq', inv_pow, Real.sq_sqrt hq'.le]
  have h := mul_le_mul_of_nonneg_left (inverse_sqrt_le hq hr) (gradedA_nonneg s)
  unfold rationalError
  push_cast
  unfold gradedA gradedB at *
  split_ifs at * <;> push_cast <;> simp only [div_eq_mul_inv] at * <;> linarith

theorem member_anchor_pos (c : Cut) {a : Basis} (ha : a ∈ factors c) : 0 < a.anchor :=
  (of_decide_eq_true (List.all_eq_true.mp (checks c) a ha)).1

theorem member_ehat (c : Cut) {a : Basis} (ha : a ∈ factors c) : gpEhat c.graph a.anchor 36 < 1 := by
  obtain ⟨hq, hr, he, _⟩ := of_decide_eq_true (List.all_eq_true.mp (checks c) a ha)
  have hq' : 0 < (a.anchor : ℝ) := by exact_mod_cast hq
  have h := (grErr_graded hq' 36).mono 36 (by norm_num) _ _ c.degree
  exact (h.trans (graded_le hq hr 10 36)).trans_lt (by exact_mod_cast he)

noncomputable def physicalFactor (c : Cut) (q : ℕ) (cover : Bool) (s : ℕ) : ℝ :=
  (if cover then grLeafFrho else grLeafFm) c.graph c.sign (grGraded q) q 36 (gpEhat c.graph q 36) s

/-- Every archived factor bounds the corresponding physical factor, with its own graph,
anchor, covered status and insertion degree. -/
theorem member_bound (c : Cut) {a : Basis} (ha : a ∈ factors c) (cover : Bool) (s : Fin 21) :
    physicalFactor c a.anchor cover s ≤ ((a.base cover s : ℝ)/2^48)^2 := by
  obtain ⟨hq, hr, he, hcheck⟩ := of_decide_eq_true (List.all_eq_true.mp (checks c) a ha)
  have hq' : 0 < (a.anchor : ℝ) := by exact_mod_cast hq
  have he' : (rationalError a.anchor 10 36 : ℝ) < 1 := by exact_mod_cast he
  have hehat : gpEhat c.graph a.anchor 36 ≤ (rationalError a.anchor 10 36 : ℝ) :=
    ((grErr_graded hq' 36).mono 36 (by norm_num) _ _ c.degree).trans (graded_le hq hr 10 36)
  have he0 := gp_grGraded_nonneg hq' s (Nat.cast_nonneg (excluded cover))
  have hs := special_sum_le c cover s
  have hform : physicalFactor c a.anchor cover s =
      (1 + grGraded a.anchor s (excluded cover) +
        2^s.val * leafS c.graph c.sign (realWeight c cover) s / a.anchor) /
      (1 - gpEhat c.graph a.anchor 36) := by
    cases cover <;>
      simp only [physicalFactor, grLeafFm, grLeafFrho, Bool.false_eq_true, ite_false, ite_true,
        excluded, realWeight, Nat.cast_ofNat, inv_pow, Real.sq_sqrt hq'.le] <;> ring_nf
  rw [hform]
  have hc := Rat.cast_le (K := ℝ) |>.mpr (hcheck cover s)
  push_cast at hc
  refine le_trans ?_ hc
  unfold factorUpper
  push_cast
  apply div_le_div₀
  · have hge : (0 : ℝ) ≤ rationalError a.anchor s (excluded cover) := he0.trans (graded_le hq hr s (excluded cover))
    positivity
  · have hw : 2^s.val * leafS c.graph c.sign (realWeight c cover) s ≤
        (2:ℝ)^s.val * (twiceMaximum c cover s / 2) := by gcongr
    rw [← mul_div_assoc] at hw
    gcongr
    exact graded_le hq hr s (excluded cover)
  · linarith
  · linarith

theorem member_sqrt (c : Cut) {a : Basis} (ha : a ∈ factors c) (cover : Bool) (s : ℕ) (hs : s ≤ 20) :
    Real.sqrt (physicalFactor c a.anchor cover s) ≤ (a.base cover s : ℝ)/2^48 :=
  Real.sqrt_le_iff.mpr ⟨by positivity, member_bound c ha cover ⟨s, by omega⟩⟩

end Sarkozy.Supplement.AnchorPrice
