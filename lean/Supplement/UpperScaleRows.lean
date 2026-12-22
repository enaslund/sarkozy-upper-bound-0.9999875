module

public import Sarkozy.UpperRecords.BandCompletion
public meta import Lean.Elab.Term

/-! # Refined ordinary LL20 and reserved LL22 coefficients in the 301 low bands

The literals come from the public Certificate 27.9 band table. Each row is checked
against the start and budget of its original completion record. The rounding
inequalities check the ceiling to twelve decimal places at the recorded root weights.
-/

@[expose] public section

namespace Sarkozy.RecordInduction.UpperScale

open Sarkozy.UpperRecords

structure LowBandRow where
  start : ℕ
  budget : ℕ
  root : ℚ
  layer : ℚ
  factor : ℚ
  deriving Inhabited

open Lean Elab Term in
elab "refinedUpperBands% " file:term : term => do
  let .lit (.strVal s) ← elabTerm file (some (mkConst ``String))
    | throwError "expected the upper-band file literal"
  let header :: lines := s.trimAscii.toString.splitOn "\n" | throwError "empty upper-band table"
  unless header == "X L LL20_g LL20_B LL20_d LL20_refined_d LL22_g LL22_B LL22_d LL22_refined_d h" do
    throwError "unexpected upper-band columns"
  unless lines.length == 301 do throwError "expected 301 low bands"
  let nat (s : String) : TermElabM Nat := do
    let some n := s.toNat? | throwError "invalid natural number '{s}'"
    return n
  let rat (s : String) : TermElabM Rat := do
    match s.splitOn "/" with
    | [a] => return (← nat a : Nat)
    | [a,b] =>
      let d ← nat b
      if d = 0 then throwError "zero denominator in band table"
      return (← nat a : Nat) / (d : Rat)
    | _ => throwError "invalid fraction '{s}'"
  let mut terms := #[]
  for line in lines do
    let [x, l, _, _, _, d20, _, _, _, d22, h] := line.splitOn " "
      | throwError "malformed upper-band row"
    terms := terms.push (mkAppN (mkConst ``LowBandRow.mk)
      #[toExpr (← nat x), toExpr (← nat l), toExpr (← rat d20), toExpr (← rat d22), toExpr (← rat h)])
  return ← Meta.mkListLit (mkConst ``LowBandRow) terms.toList

def rows : List LowBandRow := refinedUpperBands%
  (include_str ".."/".."/"certificates"/"root_caps"/"data"/"bands.txt")

def row (i : Fin 310) : LowBandRow := rows.getD i.val default

def base (i : Fin 310) := CompletionData.record i

def rootCap (i : Fin 310) : ℚ := max (row i).root ((base i).res .L).d

def largestRatio (i : Fin 310) : ℚ :=
  max (max (rootCap i / (base i).w .L .D) (rootCap i / (base i).w .D .L))
    ((row i).layer / (base i).v .L .L)

def factor (i : Fin 310) : ℚ := if i.val < 301 then (row i).factor else 1

def RowOK (i : Fin 310) : Prop :=
  let a := row i
  let R := base i
  a.start = R.start ∧ a.budget = R.budget ∧
    0 < a.factor ∧ a.factor < 1 ∧ 0 < rootCap i ∧ 0 < a.layer ∧
    rootCap i ≤ a.factor * R.w .L .D ∧ rootCap i ≤ a.factor * R.w .D .L ∧
    a.layer ≤ a.factor * R.v .L .L ∧
    a.factor * 10^12 = ((a.factor * 10^12).num : ℚ) ∧
    a.factor - 1 / 10^12 < largestRatio i ∧ largestRatio i ≤ a.factor

instance (i : Fin 310) : Decidable (RowOK i) := by unfold RowOK; infer_instance

set_option maxRecDepth 40000 in
set_option maxHeartbeats 15000000 in
theorem checked : ∀ i : Fin 310, i.val < 301 → RowOK i := by decide +kernel

/-- All nine high bands retain their original LL22 cap. -/
def selectedLayer (i : Fin 310) : ℚ :=
  if i.val < 301 then (row i).layer else (base i).cap .L .L

set_option maxRecDepth 40000 in
set_option maxHeartbeats 15000000 in
theorem layer_le_original : ∀ i : Fin 310, selectedLayer i ≤ (base i).cap .L .L := by
  decide +kernel

theorem first_factor : factor 0 = 981224812287/1000000000000 := by decide +kernel

end Sarkozy.RecordInduction.UpperScale
