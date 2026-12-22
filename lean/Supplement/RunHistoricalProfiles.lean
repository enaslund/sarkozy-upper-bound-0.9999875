import Supplement.HistoricalExecutablePrices
import Sarkozy.F3Kernel.LL20Consts
import Sarkozy.F3Kernel.LL22Consts

open Lean Sarkozy.F3Kernel Sarkozy.F3Kernel.Executable Sarkozy.Supplement.PartitionData Sarkozy.Supplement.AnchorPrice

private abbrev RowKey := Nat × Nat × Nat
private abbrev Histogram := Std.HashMap RowKey Nat

private def natural (s : String) : IO Nat := do
  let some n := s.toNat? | throw <| IO.userError "expected a nonnegative decimal integer"
  return n

private def prices (cut : Cut) (hist : Histogram) : Array (Array Nat) := Id.run do
  let fs := (bases cut).toArray
  let mut totals := Array.replicate fs.size (Array.replicate 6 0)
  for ((k,e,packed),n) in hist do
    let r : HistogramRow := ⟨k,e,packed⟩
    let i := 2*(k-2)+e%2
    for j in [:fs.size] do
      let charge := n*Executable.numerator (fs[j]!.base) r
      totals := totals.modify j (fun row => row.modify i (·+charge))
  return totals

/-- Each line is a packed token and, for a leaf, its claimed size, exponent
and packed factor multiset. The checker recomputes that profile on the
current physical cylinder before the histogram receives an integer price. -/
def main (args : List String) : IO Unit := do
  let [name,loText,path] := args | throw <| IO.userError "expected CUT START_KEY TOKEN_FILE"
  let (G,cut) ← match name with
    | "LL20" => pure (LL20,Cut.ll20)
    | "LL22" => pure (LL22,Cut.ll22)
    | _ => throw <| IO.userError "unrecognized cut"
  let lo ← natural loText
  let file ← IO.FS.Handle.mk path .read
  let mut state : St := ⟨none,[],lo,0,0,0,0,0,0⟩
  let mut position := 0
  let mut tokens := #[]
  let mut rows := #[]
  let mut hist : Histogram := {}
  let mut roots := 0
  repeat
    let line ← file.getLine
    let eof := line.isEmpty
    if !eof then
      let items := line.trimAscii.toString.splitOn " "
      let token::rest := items | throw <| IO.userError s!"empty record at token {position}"
      let t ← natural token
      match rest with
      | [] =>
        if t%4=2 then throw <| IO.userError s!"missing leaf at token {position}"
        if t%4=0 then roots := roots+1
      | [sz,ex,key] =>
        let k ← natural sz
        let e ← natural ex
        let packed ← natural key
        if t%4≠2 || k<2 || k>4 then throw <| IO.userError s!"unexpected leaf at token {position}"
        rows := rows.push (⟨k,e,packed⟩ : HistogramRow)
        hist := hist.alter (k,e,packed) (fun n => some (n.getD 0+1))
      | _ => throw <| IO.userError s!"malformed record at token {position}"
      tokens := tokens.push t
      position := position+1
    if (eof || tokens.size=1024) && !tokens.isEmpty then
      let some next := checkSegment G tokens.toList state rows.toList |
        throw <| IO.userError s!"rejected physical token or profile in range [{position-tokens.size},{position})"
      state := next
      tokens := #[]
      rows := #[]
    if eof then break
  if roots=0 || state.cur.isSome || !state.stack.isEmpty || state.cmass≠state.lmass then
    throw <| IO.userError "incomplete historical archive"
  let census := hist.fold (fun total _ count => total+count) 0
  if census≠state.nl then throw <| IO.userError "physical leaf count differs from histogram"
  IO.println (Json.mkObj [("cut",toJson name),("lo",toJson lo),("hi",toJson state.last),
    ("roots",toJson roots),("leaves",toJson state.nl),("mass",toJson state.cmass),
    ("tokens",toJson position),("profiles",toJson hist.size),("prices",toJson (prices cut hist))]).compress
