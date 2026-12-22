module

public import Supplement.LowBandPlan
public meta import Lean.Elab.Command

/-! Split the finite replay into small kernel reductions. Each leaf is an
ordinary theorem checked by the kernel. The interval joins are arithmetic. -/

@[expose] public section

namespace Sarkozy.RecordInduction.ChargeIntervals.Fixed

def VerifiedRange (lo hi : ℕ) : Prop :=
  ∀ k : Fin 310, lo ≤ k.val → k.val < hi → bandOK k = true

instance (lo hi : ℕ) : Decidable (VerifiedRange lo hi) := by unfold VerifiedRange; infer_instance

theorem joinRange {a b c : ℕ} (h₀ : VerifiedRange a b) (h₁ : VerifiedRange b c) : VerifiedRange a c := by
  intro k ha hc
  by_cases hb : k.val < b
  · exact h₀ k ha hb
  · exact h₁ k (by omega) hc

open Lean Elab Command in
elab "verify_low_bands " lo:num " to " hi:num " as " name:ident : command => do
  let rec emit (a b : Nat) (id : Ident) : Nat → CommandElabM Unit
    | 0 => throwError "verification tree too deep"
    | fuel+1 => do
      let l := Syntax.mkNumLit (toString a)
      let r := Syntax.mkNumLit (toString b)
      if b - a ≤ 3 then
        elabCommand (← `(set_option maxRecDepth 100000 in
          set_option maxHeartbeats 3000000 in
          theorem $id : VerifiedRange $l $r := by decide +kernel))
      else
        let mid := (a+b)/2
        let left := mkIdent (id.getId.appendAfter "_left")
        let right := mkIdent (id.getId.appendAfter "_right")
        emit a mid left fuel
        emit mid b right fuel
        elabCommand (← `(theorem $id : VerifiedRange $l $r := joinRange $left $right))
  let a := lo.getNat
  let b := hi.getNat
  unless a < b && b ≤ 301 do throwError "invalid low-band range"
  emit a b name 12

end Sarkozy.RecordInduction.ChargeIntervals.Fixed
