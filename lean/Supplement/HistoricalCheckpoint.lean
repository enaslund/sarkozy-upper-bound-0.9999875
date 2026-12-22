module

public import Supplement.HistoricalSegments
public meta import Lean.Elab.Term
public meta import Lean.Meta.Reduce

/-! # Literal checkpoints for long historical split trees

The elaborator supplies a candidate machine state as ordinary constructors and
natural numbers. A segment's transition must still be proved by the kernel.
Materializing the state keeps later segments independent of earlier reductions.
-/

@[expose] public section

namespace Sarkozy.HistoricalSegments

open Sarkozy.F3Kernel

open Lean Elab Term Meta in
elab "stateAfter% " t:term : term => do
  let ty := mkApp (mkConst ``Option [.zero]) (mkConst ``St)
  let e ← instantiateMVars (← elabTerm t (some ty))
  let reduced ← withOptions (fun opts => exponentiation.threshold.set opts
    (max 10000 (exponentiation.threshold.get opts))) <| withTransparency .all <| reduce e
  unless reduced.isAppOfArity ``Option.some 2 do
    throwErrorAt t "the token fragment did not yield a machine state"
  let st := reduced.appArg!
  unless st.isAppOfArity ``St.mk 9 do
    throwErrorAt t "the resulting state could not be materialized"
  let literal (n : Expr) := n.isRawNatLit || n.isConstOf ``Nat.zero
  let cylinder (c : Expr) := c.isAppOfArity ``Cyl.mk 4 && c.getAppArgs.all literal
  let fields := st.getAppArgs
  unless (fields.extract 2 9).all literal do
    throwErrorAt t "a checkpoint accumulator did not reduce to a numeral"
  let current := fields[0]!
  unless current.isAppOfArity ``Option.none 1 ||
      (current.isAppOfArity ``Option.some 2 && cylinder current.appArg!) do
    throwErrorAt t "the current checkpoint cylinder contains an unevaluated mask"
  let mut stack := fields[1]!
  while stack.isAppOfArity ``List.cons 3 do
    unless cylinder stack.getAppArgs[1]! do
      throwErrorAt t "a pending checkpoint cylinder contains an unevaluated mask"
    stack := stack.appArg!
  unless stack.isAppOfArity ``List.nil 1 do
    throwErrorAt t "the pending cylinder stack was not fully materialized"
  return st

end Sarkozy.HistoricalSegments
