module

public import Supplement.IndexMomentArithmetic

public section

/-! Executable replay of the finite hypothesis in `IndexMoment.moment_of_unit_sum`.
Run from `lean/` with `lake env lean --run Supplement/IndexMomentReplay.lean`.
The optional upper cutoff allows quick prefix checks. The Eratosthenes sieve
visits exactly the indices prescribed by the paper. Their integer prices come
from the Lean definition used in the theorem. Execution produces no Lean axiom
or proof of the complete sum. -/

open Sarkozy.RecordInduction.IndexMoment

private def replayUnits (limit : Nat) : Nat × Nat := Id.run do
  let mut composite : ByteArray := ⟨Array.replicate limit 0⟩
  for predecessor in [1 : limit.sqrt] do
    let i := predecessor + 1
    if composite[i]! == 0 then
      for j in (⟨i*i, limit, i, Nat.zero_lt_succ _⟩ : Std.Legacy.Range) do
        composite := composite.set! j 1
  let mut count := 0
  let mut units := 0
  for p in [3 : limit : 4] do
    if composite[p]! == 0 then
      count := count + 1
      units := units + priceUnits p
  return (count, units)

def main (args : List String) : IO UInt32 := do
  let limit ← match args with
    | [] => pure Sarkozy.PartV.Q3
    | [s] => match s.toNat? with
      | some n => pure n
      | none => throw (IO.userError "expected a natural upper cutoff")
    | _ => throw (IO.userError "expected at most one upper cutoff")
  let (count, units) := replayUnits limit
  IO.println s!"p < {limit}, count {count}, units {units}"
  if limit == Sarkozy.PartV.Q3 && units > 225086593000000000 then return 1
  return 0
