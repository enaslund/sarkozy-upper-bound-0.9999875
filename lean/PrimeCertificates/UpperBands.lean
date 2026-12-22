module

public import Supplement.VerifiedLocalLayers
public meta import Lean.Data.Json

/-! Per-prime constants for the band inflation in §§25 and 27. The two
root refinements use the ratio of the refined cap to the original cap.
The remaining cuts use the positive envelope from the Route A certificate. -/

@[expose] public section

namespace Sarkozy.RecordInduction.UpperPrime

open Sarkozy.RecordInduction.UpperScale Sarkozy.PartV Sarkozy.UpperCapsPaper

structure Params where
  g : ℚ
  B : ℚ
  deriving Inhabited

open Lean Elab Term in
private meta def readQ (s : String) : TermElabM ℚ := do
  let nat (s : String) : TermElabM Nat := do
    let some n := s.toNat? | throwError "expected unsigned number, got {s}"
    return n
  match s.splitOn "/" with
  | [a,b] =>
    let den ← nat b
    if den == 0 then throwError "zero denominator"
    return (← nat a : ℚ) / den
  | [a] =>
    let (a,e) ← match a.splitOn "E-" with
      | [a] => pure (a, 0)
      | [a,e] => pure (a, ← nat e)
      | _ => throwError "invalid exponent in {s}"
    match a.splitOn "." with
    | [w,f] => return (← nat (w ++ f) : ℚ) / 10 ^ (f.length + e)
    | [w] => return (← nat w : ℚ) / 10 ^ e
    | _ => throwError "invalid decimal {s}"
  | _ => throwError "invalid fraction {s}"

open Lean Elab Term in
elab "lowPrimeConstants% " file:term : term => do
  let .lit (.strVal s) ← elabTerm file (some (mkConst ``String)) | throwError "expected literal"
  let _ :: lines := s.trimAscii.toString.splitOn "\n" | throwError "empty band table"
  unless lines.length == 301 do throwError "expected 301 band starts"
  let mut pairs := #[]
  for l in lines do
    let [_, _, g, b, d, ref, g', b', d', ref', _] := l.splitOn " " | throwError "malformed row"
    let get (g b d ref : String) := do
      let d ← readQ d
      if d == 0 then throwError "zero unrefined cap"
      -- The verifier rounds the improved negative coefficient times d/g upward.
      let refined := (← readQ g) * (← readQ ref) / d
      return mkAppN (mkConst ``Params.mk) #[toExpr refined,toExpr (← readQ b)]
    pairs := pairs.push <| mkAppN (mkConst ``Prod.mk [.zero,.zero])
      #[mkConst ``Params,mkConst ``Params,← get g b d ref, ← get g' b' d' ref']
  let pairType ← Meta.mkAppM ``Prod #[mkConst ``Params, mkConst ``Params]
  return ← Meta.mkListLit pairType pairs.toList

set_option maxRecDepth 40000 in
noncomputable def low : List (Params × Params) := lowPrimeConstants%
  (include_str ".."/".."/"certificates"/"root_caps"/"data"/"bands.txt")

inductive CommonCut | fl | ff | el | fe | obsG | obsC deriving DecidableEq
inductive Cut | root | layer | common (c : CommonCut) deriving DecidableEq

open Lean Elab Term in
elab "routePrimeConstants% " file:term : term => do
  let .lit (.strVal s) ← elabTerm file (some (mkConst ``String)) | throwError "expected literal"
  let points ← ofExcept (Json.parse s >>= fun j => j.getObjVal? "points")
  let get (bits : Nat) (cut : String) : TermElabM Expr := do
    let r ← ofExcept <| points.getObjVal? (toString bits) >>= (·.getObjVal? cut)
    let g ← ofExcept <| r.getObjVal? "g" >>= Json.getStr?
    let b ← ofExcept <| r.getObjVal? "positive_B" >>= (·.getObjVal? "hi") >>= Json.getStr?
    return mkAppN (mkConst ``Params.mk) #[toExpr (← readQ g), toExpr (← readQ b)]
  let mut entries := #[]
  for b in [47,48] do
    for c in ["FL22","FF22","EL22","FE22"] do entries := entries.push (← get b c)
  for b in [52,53,54,55,56,57,58,60,64] do entries := entries.push (← get b "LL22")
  return ← Meta.mkListLit (mkConst ``Params) entries.toList

def route : List Params := routePrimeConstants%
  (include_str ".."/".."/"certificates"/"high_roots"/"data"/"route_a.json")

/-- The two observed compressions retain the positive envelope of EL22
(§25, observed EL22 caps). -/
def commonParams (high : Bool) (c : CommonCut) : Params :=
  let offset := if high then 4 else 0
  let entry (i : ℕ) := route.getD (offset+i) default
  match c with
  | .fl => entry 0
  | .ff => entry 1
  | .el => entry 2
  | .fe => entry 3
  | .obsG => ⟨if high then 2.245405779 else 2.268819655, (entry 2).B⟩
  | .obsC => ⟨if high then 0.056393528 else 0.079761731, (entry 2).B⟩

noncomputable def params (k : Fin 310) : Cut → Params
  | .root => if k.val < 301 then ((low.getD k.val default).1)
      else ⟨(capRow k .LL20).g,(capRow k .LL20).B⟩
  | .layer => if k.val < 301 then ((low.getD k.val default).2)
      else route.getD (8 + (k.val - 301)) default
  | .common c => commonParams (decide (2^48 ≤ (bandOf k).1)) c

def sides (c : CommonCut) : Sarkozy.PartV.PType × Sarkozy.PartV.PType := match c with
  | .fl => (.D,.L)
  | .ff => (.D,.D)
  | .el => (.S,.L)
  | .fe => (.D,.S)
  | .obsG => (.R,.L)
  | .obsC => (.C,.L)

def cap (k : Fin 310) : Cut → ℚ
  | .root => if k.val < 301 then rootCap k else capD k .LL20
  | .layer => selectedLayer k
  | .common c =>
    let d := (base k).cap
    min (d (sides c).1 (sides c).2) (d (sides c).2 (sides c).1)

end Sarkozy.RecordInduction.UpperPrime
