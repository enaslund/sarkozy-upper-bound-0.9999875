module

public import Supplement.HistoricalNativeCore
public meta import Lean.Elab.Term

/-! The 24 coefficient vectors used by the standalone reader. Their values
are compared to the mathematical bases in HistoricalNativeAgreement. -/
@[expose] public section
namespace Sarkozy.F3Kernel.Executable.Archive

structure Basis where
  ordinary : List Nat
  covered : List Nat
  deriving Inhabited, DecidableEq

def Basis.base (a : Basis) (cover : Bool) (s : Nat) : Nat :=
  (if cover then a.covered else a.ordinary)[s]?.getD 0

open Lean Elab Term in
elab "physicalBases% " data:term : term => do
  let .lit (.strVal s) ← elabTerm data (some (mkConst ``String))
    | throwError "expected a factor file"
  let numbers ← (s.splitToList Char.isWhitespace |>.filter (!·.isEmpty)).mapM fun word => do
    let some n := word.toNat? | throwError "invalid factor integer"
    return n
  let (count::36::20::_::rest) := numbers | throwError "invalid historical factor header"
  let entries := rest.toArray
  unless (count==19 || count==5) && entries.size==161*count do throwError "invalid grid length"
  let mut out := #[]
  for j in [:count] do
    let index := if count==19 then j else 52+2*j
    unless entries[161*j]! == index do throwError "unexpected anchor"
    let row := entries.extract (161*j+1) (161*(j+1))
    unless (row.extract 21 80 ++ row.extract 101 160).all (· == 0) do throwError "unused factors must be zero"
    out := out.push <| mkApp2 (mkConst ``Basis.mk) (toExpr (row.extract 0 21).toList) (toExpr (row.extract 80 101).toList)
  Meta.mkListLit (mkConst ``Basis) out.toList

def ll20Bases : List Basis :=
  (physicalBases% (include_str ".."/".."/"certificates"/"root_caps"/"data"/"LL20_factors.txt")) ++
  (physicalBases% (include_str ".."/".."/"certificates"/"high_roots"/"data"/"LL20_factors.txt"))

def ll22Bases : List Basis :=
  (physicalBases% (include_str ".."/".."/"certificates"/"root_caps"/"data"/"LL22_factors.txt")) ++
  (physicalBases% (include_str ".."/".."/"certificates"/"high_roots"/"data"/"LL22_factors.txt"))

end Sarkozy.F3Kernel.Executable.Archive
