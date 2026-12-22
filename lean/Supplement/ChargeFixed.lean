module

public import Supplement.ChargeIntervals

/-! Fixed-point interval operations. Endpoints are integer multiples of 2^-400.
Rounding uses integer division at each multiplication or reciprocal. -/

@[expose] public section

namespace Sarkozy.RecordInduction.ChargeIntervals.Fixed

open Finset

abbrev D : ℤ := (grid : ℤ)
structure Box where
  l : ℤ
  u : ℤ
  deriving Inhabited
abbrev B := Option Box

def ratLo (q : ℚ) := q.num * D / q.den
def ratHi (q : ℚ) := -((-q.num * D) / q.den)
def bound (l u : ℚ) : B := some ⟨ratLo l,ratHi u⟩
def pt (q : ℚ) := bound q q
def add (a b : B) : B := do let x ← a; let y ← b; return ⟨x.l+y.l,x.u+y.u⟩
def sub (a b : B) : B := do let x ← a; let y ← b; return ⟨x.l-y.u,x.u-y.l⟩
def mul (a b : B) : B := do
  let x ← a
  let y ← b
  let p := x.l*y.l
  let q := x.l*y.u
  let r := x.u*y.l
  let s := x.u*y.u
  return ⟨min (min p q) (min r s) / D, -(-(max (max p q) (max r s)) / D)⟩
def recip (a : B) : B := do
  let x ← a
  if 0 < x.l then return ⟨D*D/x.u, -(-(D*D)/x.l)⟩ else none
def div (a b : B) := mul a (recip b)
def pos (a : B) : B := a.map fun x => ⟨max 0 x.l,max 0 x.u⟩
def pow (a : B) : ℕ → B
  | 0 => pt 1
  | n+1 => mul (pow a n) a
def floor (a : B) : B := a.map fun x => ⟨(max 0 (x.l/D))*D, (max 0 (x.u/D))*D⟩
def divideNat (a : Box) (n : ℕ) : Box := ⟨a.l/n,-((-a.u)/n)⟩
def squarePos (x : Box) := Box.mk (x.l*x.l/D) (-(-(x.u*x.u)/D))
def squareIter (x : Box) : ℕ → Box
  | 0 => x
  | n+1 => squarePos (squareIter x n)
def taylor (t : B) : ℕ → B
  | 0 => pt 0
  | n+1 => add (taylor t n) (mul (pow t n) (pt (1/n.factorial)))
def exp (a : B) : B := do
  let x ← a
  if -(64*D) ≤ x.l ∧ x.u ≤ 64*D then
    let t := some (divideNat x divisor)
    let y ← add (taylor t 8) (bound (-smallError) smallError)
    if 0 ≤ y.l then return squareIter y halveCount else none
  else none
def below (a : B) (q : ℚ) := a.any fun x => decide (x.u * q.den ≤ q.num * D)
def above (a : B) (q : ℚ) := a.any fun x => decide (q.num * D ≤ x.l * q.den)

end Sarkozy.RecordInduction.ChargeIntervals.Fixed
