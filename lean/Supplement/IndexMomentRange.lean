module

public import Supplement.IndexMomentBlockCheck
public meta import Supplement.IndexMomentBlockCheck
public meta import Lean.Elab.Command

/-! Checked subtotals with literal endpoints and budgets. Keeping these three
numbers in the type avoids evaluating a distant prime prefix when adjacent
intervals are assembled. -/

@[expose] public section

namespace Sarkozy.RecordInduction.IndexMoment

structure RangeBound (lo hi cap : ℕ) : Prop where
  upper : IndexCert.smallSum integerPrice hi ≤ IndexCert.smallSum integerPrice lo + cap

theorem RangeBound.ofBlock (lo len hints cap : ℕ) (h : blockTotal lo len hints = cap) :
    RangeBound lo (lo+len) cap := ⟨checkedBlock lo len hints cap h⟩

theorem RangeBound.join (a b c u v t : ℕ) (hu : RangeBound a b u) (hv : RangeBound b c v)
    (h : u+v = t) : RangeBound a c t := by
  subst t
  exact ⟨consecutiveBlocks hu.upper hv.upper⟩

theorem RangeBound.append {a b c u v : ℕ} (hu : RangeBound a b u) (hv : RangeBound b c v) :
    RangeBound a c (u+v) := RangeBound.join a b c u v (u+v) hu hv rfl

open Lean Elab Command

/-- Compile each group of sixteen joins independently. The checked propositional
arguments at every boundary contain only natural-number literals. -/
elab "index_price_range " decl:ident start:num stop:num : command => do
  let a := start.getNat
  let b := stop.getNat
  if b ≤ a then throwErrorAt stop "expected a larger upper endpoint"
  let mut parts : Array (Nat × Nat × Nat × TSyntax `term) := #[]
  for j in [:((b-a+511)/512)] do
    let lo := a+j*512
    let len := min 512 (b-lo)
    let hints := blockHints lo len
    let cap := blockTotal lo len hints
    let id := mkIdent (decl.getId.appendAfter s!"_leaf{j}")
    elabCommand (← `(set_option Elab.async false in
      set_option maxRecDepth 30000 in set_option maxHeartbeats 3000000 in
      private theorem $id : RangeBound $(quote lo) $(quote (lo+len)) $(quote cap) :=
        RangeBound.ofBlock $(quote lo) $(quote len) $(quote hints) $(quote cap) (by decide +kernel)))
    parts := parts.push (lo, lo+len, cap, id)
  let mut level := 0
  while parts.size > 1 do
    let mut groups : Array (Nat × Nat × Nat × TSyntax `term) := #[]
    for g in [:((parts.size+15)/16)] do
      let mut nodes := parts.extract (16*g) (16*g+16)
      while nodes.size > 1 do
        let mut next := #[]
        for i in [:nodes.size:2] do
          let (lo,m,u,h) := nodes[i]!
          if i+1 < nodes.size then
            let (_,hi,v,k) := nodes[i+1]!
            let t := u+v
            let pr ← `(RangeBound.join $(quote lo) $(quote m) $(quote hi)
              $(quote u) $(quote v) $(quote t) $h $k rfl)
            next := next.push (lo, hi, t, pr)
          else
            next := next.push (lo, m, u, h)
        nodes := next
      let (lo,hi,cap,pr) := nodes[0]!
      let id := mkIdent (decl.getId.appendAfter s!"_group{level}_{g}")
      elabCommand (← `(set_option Elab.async false in
        private theorem $id : RangeBound $(quote lo) $(quote hi) $(quote cap) := $pr))
      groups := groups.push (lo, hi, cap, id)
    parts := groups
    level := level+1
  let (_,_,cap,pr) := parts[0]!
  elabCommand (← `(public theorem $decl : RangeBound $(quote a) $(quote b) $(quote cap) := $pr))

end Sarkozy.RecordInduction.IndexMoment
