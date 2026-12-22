module

public import Supplement.IndexMomentBlocks
public meta import Supplement.IndexMomentBlocks
public meta import Lean.Elab.Command

/-! The elaborator supplies small factors and subtotal numerals. Both are checked
by `checkedBlock` in the kernel. Each local proof has bounded reduction depth. -/

open Lean Elab Command Sarkozy.RecordInduction.IndexMoment

public meta section

def Sarkozy.RecordInduction.IndexMoment.blockHints (start len : Nat) : Nat := Id.run do
  let mut hints := 0
  for i in [0:len] do
    let p := 4*(start+i)+3
    let f := p.minFac
    hints := 8192*hints + (if f == p then 0 else f)
  return hints

/-- Prove a consecutive group of ceiling bounds, grouping the trial-factor
checks into kernel-sized blocks and assembling the inequalities in a tree. -/
elab "index_price_certificate " decl:ident start:num stop:num : command => do
  let a := start.getNat
  let b := stop.getNat
  if b ≤ a then throwErrorAt stop "expected a larger upper endpoint"
  let mut pieces : Array (TSyntax `term) := #[]
  let mut total := 0
  let blockSize := 512
  for j in [:((b-a+blockSize-1)/blockSize)] do
    let lo := a+j*blockSize
    let len := min blockSize (b-lo)
    let hints := blockHints lo len
    let cap := blockTotal lo len hints
    let id := mkIdent (decl.getId.appendAfter s!"_block{j}")
    elabCommand (← `(set_option Elab.async false in
      set_option maxRecDepth 30000 in
      set_option maxHeartbeats 3000000 in
      private theorem $id :
        Sarkozy.IndexCert.smallSum integerPrice $(quote (lo+len)) ≤
        Sarkozy.IndexCert.smallSum integerPrice $(quote lo) + $(quote cap) :=
      checkedBlock $(quote lo) $(quote len) $(quote hints) $(quote cap) (by decide +kernel)))
    pieces := pieces.push id
    total := total+cap
  while pieces.size > 1 do
    let mut next := #[]
    for i in [:pieces.size:2] do
      let h := pieces[i]!
      if i+1 < pieces.size then
        let k := pieces[i+1]!
        next := next.push (← `(consecutiveBlocks $h $k))
      else
        next := next.push h
    pieces := next
  let pr := pieces[0]!
  elabCommand (← `(public theorem $decl :
      Sarkozy.IndexCert.smallSum integerPrice $(quote b) ≤
      Sarkozy.IndexCert.smallSum integerPrice $(quote a) + $(quote total) := $pr))

end
