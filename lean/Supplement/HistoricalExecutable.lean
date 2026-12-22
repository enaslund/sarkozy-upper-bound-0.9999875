module

public import Sarkozy.F3Kernel.Checker
public meta import Lean.Elab.Term

/-! A compiled evaluation of the same packed-token transition used in historical
proofs. The equalities below are checked in the kernel. A computed checkpoint
remains a candidate until its transition has been verified. -/
@[expose] public section
namespace Sarkozy.F3Kernel.Executable

universe u

open Lean Elab Term in
/-- Reuse the defining expression, substituting only the named runtime
implementations. Each use is followed by an equality with the original. -/
elab "executableBody% " original:ident " [" sources:ident,* "]" " [" targets:ident,* "]" : term => do
  let defn ← getConstInfoDefn (← realizeGlobalConstNoOverloadWithInfo original)
  let mut substitutions := #[]
  for src in sources.getElems, dst in targets.getElems do
    substitutions := substitutions.push (← realizeGlobalConstNoOverloadWithInfo src, ← realizeGlobalConstNoOverloadWithInfo dst)
  return defn.value.replace fun e => do
    let .const name levels := e | none
    let (_,replacement) ← substitutions.find? (fun pair => pair.1 == name)
    return mkConst replacement levels

/-- Structural recursion with the type of the eliminator used by the token
checker. It has executable code even for higher-order loop accumulators. -/
def iterate {motive : Nat → Sort u} (initial : motive 0)
    (next : (n : Nat) → motive n → motive (n+1)) : (n : Nat) → motive n
  | 0 => initial
  | n+1 => next n (iterate initial next n)

theorem iterate_eq : @iterate.{u} = @Nat.rec.{u} := by
  funext motive initial next n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (next n) ih

def hSum := executableBody% F3Kernel.hSum [Nat.rec] [iterate]
theorem hSum_eq : hSum = F3Kernel.hSum := by
  delta hSum F3Kernel.hSum
  rw [iterate_eq]

def adjSum := executableBody% F3Kernel.adjSum [Nat.rec] [iterate]
theorem adjSum_eq : adjSum = F3Kernel.adjSum := by
  delta adjSum F3Kernel.adjSum
  rw [iterate_eq]

def uLoop := executableBody% F3Kernel.uLoop [Nat.rec] [iterate]
theorem uLoop_eq : uLoop = F3Kernel.uLoop := by
  delta uLoop F3Kernel.uLoop
  rw [iterate_eq]

def witSwitch := executableBody% F3Kernel.witSwitch [F3Kernel.hSum,F3Kernel.adjSum] [hSum,adjSum]
theorem witSwitch_eq : witSwitch = F3Kernel.witSwitch := by
  delta witSwitch F3Kernel.witSwitch
  rw [hSum_eq,adjSum_eq]

def cLoop := executableBody% F3Kernel.cLoop [Nat.rec,F3Kernel.uLoop,F3Kernel.witSwitch] [iterate,uLoop,witSwitch]
theorem cLoop_eq : cLoop = F3Kernel.cLoop := by
  delta cLoop F3Kernel.cLoop
  rw [iterate_eq,uLoop_eq,witSwitch_eq]

def leafCheck := executableBody% F3Kernel.leafCheck [F3Kernel.hSum,F3Kernel.cLoop] [hSum,cLoop]
theorem leafCheck_eq : leafCheck = F3Kernel.leafCheck := by
  delta leafCheck F3Kernel.leafCheck
  rw [hSum_eq,cLoop_eq]

def step := executableBody% F3Kernel.step [F3Kernel.leafCheck] [leafCheck]
theorem step_eq : step = F3Kernel.step := by
  delta step F3Kernel.step
  rw [leafCheck_eq]

def run (G : Consts) : List Nat → St → Option St
  | [], st => some st
  | t :: ts, st => (step G st t).bind (run G ts)

theorem run_eq (G : Consts) (ts : List Nat) (s : St) : run G ts s = F3Kernel.run G ts s := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    rw [run,step_eq,show run G ts = F3Kernel.run G ts from funext ih]
    cases e : F3Kernel.step G s t <;> simp only [F3Kernel.run,e,Option.bind_none,Option.bind_some]

end Sarkozy.F3Kernel.Executable
