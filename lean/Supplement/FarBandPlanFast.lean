module

public import Supplement.FarBandPlan

/-! Natural endpoints for the positive intervals in the far-cell recurrence.
Multiplication rounds outward by a bit shift. Positive-part subtraction uses
truncated natural subtraction at the opposite endpoints. -/
@[expose] public section

namespace Sarkozy.RecordInduction.ChargeIntervals.Fixed

namespace Fast

structure Interval where
  lo : Nat
  hi : Nat

def readInterval (s : B) : Option Interval := do
  let t ← s
  if 0 ≤ t.l ∧ t.l ≤ t.u then return ⟨t.l.toNat, t.u.toNat⟩ else none

def addI (a b : Interval) : Interval := ⟨a.lo+b.lo, a.hi+b.hi⟩
def jumpI (a b : Interval) : Interval := ⟨a.lo-b.hi, a.hi-b.lo⟩
def lowerMul (a b : Nat) := (a*b) >>> 400
def upperMul (a b : Nat) := (a*b+(grid-1)) >>> 400
def mulI (a b : Interval) : Interval := ⟨lowerMul a.lo b.lo, upperMul a.hi b.hi⟩
def invI (a : Interval) : Interval :=
  ⟨grid^2/a.hi, (grid^2+(a.lo-1))/a.lo⟩
def powI (a : Interval) : ℕ → Interval
  | 0 => ⟨grid, grid⟩
  | n+1 => mulI (powI a n) a

structure Config where
  width : Interval
  fade : Interval
  invN : Interval
  growth : Interval
  left : Interval
  right : Interval
  density : Interval
  edge : Interval

def config (c : FarConfig) : Option Config := do
  return ⟨← readInterval farWidth, ← readInterval farFade, ← readInterval c.invN,
    ← readInterval c.growth, ← readInterval c.left, ← readInterval c.right,
    ← readInterval c.density, ← readInterval c.edge⟩

structure State where
  u : Interval
  invU : Interval
  radius : Interval
  price : Interval
  previous : Interval
  total : Interval

def state (s : FarState) : Option State := do
  let t ← readInterval s.u
  if t.lo = 0 then return ← none
  return ⟨t, ← readInterval s.invU, ← readInterval s.radius, ← readInterval s.price,
    ← readInterval s.previous, ← readInterval s.total⟩

def step (c : Config) (d : ℕ) (s : State) : State :=
  let v := addI s.u c.width
  let invV := invI v
  let g := mulI s.price c.invN
  let restart := mulI (mulI s.price s.radius) s.radius
  let main := mulI (mulI c.density g) (addI (mulI c.left s.invU) (mulI c.right invV))
  let boundary := mulI (mulI c.edge (jumpI g s.previous)) s.invU
  let cost := mulI (powI s.radius (d-2)) (addI (addI restart main) boundary)
  ⟨v, invV, mulI s.radius c.fade, mulI s.price c.growth, g, addI s.total cost⟩

def advance (c : Config) (d : ℕ) : ℕ → State → State
  | 0, s => s
  | n+1, s => advance c d n (step c d s)

def block (b prevN n d start len : ℕ) : Option Nat := do
  let c ← config (farConfig b n d)
  let s ← state (farInitial b prevN n start)
  return (advance c d len s).total.hi

end Fast

end Sarkozy.RecordInduction.ChargeIntervals.Fixed
