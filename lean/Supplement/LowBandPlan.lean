module

public import Supplement.ChargeFixed
public import Supplement.ChargeLogDigits
public import Supplement.UpperChargeCells
public import Supplement.UpperPriceCheck

/-! Rational replay of the two recorded log cells in each of the first 301 bands. -/

@[expose] public section

open Finset

namespace Sarkozy.RecordInduction.ChargeIntervals.Fixed

open Sarkozy.Certificates Sarkozy.PartV Sarkozy.HsumProof Sarkozy.PaperNumbers
  Sarkozy.NumericalFields Sarkozy.Misc

def logBracket (j : ℕ) : Interval :=
  let n := (logDigits[j]?.getD 0 : ℚ)
  ⟨(n-1)/10^78, (n+2)/10^78⟩

def logOK (j n : ℕ) : Bool :=
  below (exp (pt (logBracket j).lo)) n && above (exp (pt (logBracket j).hi)) n

def aQ : ℚ := 1814179 / 2000000000

/-- Each cell needs its own price and its predecessor's normalized price. -/
structure Cell where
  u : B
  v : B
  width : B
  fadeStep : B
  radius : B
  price : B
  g : B
  jump : B

def makeCell (l h v : B) (budget : ℕ) (prev : B) : Cell :=
  let n := floor (div (pt budget) v)
  let pi := exp (mul (mul (pt (2*aQ)) n) v)
  let g := div pi n
  ⟨l, v, h, exp (mul (pt (-1/2)) h), exp (mul (pt (-1/2)) l), pi, g, pos (sub g prev)⟩

def charge (d : ℕ) (c : Cell) (err : B) : B :=
  let α := pt ((d:ℚ)/2-1)
  let z := mul α c.width
  let fade := pow c.fadeStep (d-2)
  let f := div (sub (pt 1) (mul (add (pt 1) z) fade)) z
  let left := div (sub (sub (pt 1) fade) f) α
  let right := div f α
  let restart := mul (mul c.price c.radius) c.radius
  let main := mul (mul (add (pt (1/2)) err) c.g)
    (add (mul left (recip c.u)) (mul right (recip c.v)))
  let boundary := mul (mul (mul (pt 2) err) c.jump) (recip c.u)
  mul (pow c.radius (d-2)) (add (add restart main) boundary)

def bandCellsQ (i : Fin 310) : Cell × Cell × B :=
  let x := bound (logBracket i.val).lo (logBracket i.val).hi
  let y := bound (logBracket (i.val+1)).lo (logBracket (i.val+1)).hi
  let h := mul (pt (1/2)) (sub y x)
  let mid := add x h
  let L := (UpperScale.base i).budget
  let c := makeCell x h mid L (pt 0)
  (c, makeCell mid h y L c.g, div (pt (2411/5000000)) x)

def bandChargeQ (i : Fin 310) (d : ℕ) : B :=
  let (c₀,c₁,e) := bandCellsQ i
  add (charge d c₀ e) (charge d c₁ e)

def bandOK (i : Fin 310) : Bool :=
  (logOK i.val (bandOf i).1 && logOK (i.val+1) (bandOf i).2) &&
  decide ((bandOf i).1 < 2^52) &&
  (List.range 5).all (fun n => below (bandChargeQ i (n+3)) (UpperPrice.chargeQ i (n+3)))

end Sarkozy.RecordInduction.ChargeIntervals.Fixed

