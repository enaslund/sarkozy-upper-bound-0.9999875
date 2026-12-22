module

public import Supplement.SelectedStageData
public import Supplement.ChargeFixedExp

/-! Fixed-point evaluation on the actual geometric log cells of the five
middle pieces above the BMOR threshold. The integer log witnesses have
78 decimal places and are checked by exponentiation in both directions. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Selected.StagePrice.Cells
open ChargeIntervals.Fixed

structure Grid where
  x : ℕ
  y : ℕ
  n : ℕ
  logX : ℕ
  logY : ℕ

def grid : Fin 5 → Grid :=
  ![⟨4800162890, 17179869184, 236, 22291915689701129842189813742422682826796956160675349814296007436514414255747854, 23567004139038140520185892129578003314567004568248678640103120322775383146969620⟩,
    ⟨17179869184, 68719476736, 256, 23567004139038140520185892129578003314567004568248678640103120322775383146969620, 24953298500158031139020356372494356450718004836969189148344480341762170390909009⟩,
    ⟨68719476736, 1099511627776, 512, 24953298500158031139020356372494356450718004836969189148344480341762170390909009, 27725887222397812376689284858327062723020005374410210164827200379735744878787788⟩,
    ⟨1099511627776, 35184372088832, 640, 27725887222397812376689284858327062723020005374410210164827200379735744878787788, 31191623125197538923775445465617945563397506046211486435430600427202712988636262⟩,
    ⟨35184372088832, 183618441838592, 306, 31191623125197538923775445465617945563397506046211486435430600427202712988636262, 32843881034814567483949035635071842088817327977021201764686885126530102473267319⟩]

def low (digits : ℕ) : ℚ := (digits : ℚ)/10^78
def high (digits : ℕ) : ℚ := (digits+1 : ℚ)/10^78
def logBox (digits : ℕ) : B := bound (low digits) (high digits)
def logChecks (digits n : ℕ) : Bool :=
  below (exp (pt (low digits))) n && above (exp (pt (high digits))) n

def step (G : Grid) : B := div (sub (logBox G.logY) (logBox G.logX)) (pt G.n)
def coord (G : Grid) (j : ℕ) : B := add (logBox G.logX) (mul (pt j) (step G))

def pricePair (v : B) : B × B :=
  let n := floor (div (pt 570) v)
  let price := exp (mul (mul (pt (2*anchor)) n) v)
  (price,div price n)

/-- Horner evaluation of the first twenty positive logarithm terms. -/
def poly (z : B) (start : ℕ) : ℕ → B
  | 0 => pt 0
  | k+1 => mul z (add (pt (1/((start:ℚ)+1))) (poly z (start+1) k))

def logQ (z : B) := add (poly z 0 20) (mul (pt 2) (pow z 21))

def cell (G : Grid) (three : Bool) (j : ℕ) : B :=
  let u := coord G j
  let v := coord G (j+1)
  let w := step G
  let (pi,g) := pricePair v
  let prev := if j=0 then pt 0 else (pricePair u).2
  let jump := pos (sub g prev)
  let e := div (pt (2411/5000000)) (logBox G.logX)
  let z := mul (pt (1/2)) w
  let fade := exp (mul (pt (-1/2)) w)
  let frac := div (sub (pt 1) (mul (add (pt 1) z) fade)) z
  let chord := add (div (mul (pt 2) (sub (sub (pt 1) fade) frac)) u) (div (mul (pt 2) frac) v)
  let integral := if three then chord else logQ (div w v)
  let radius := if three then exp (mul (pt (-1/2)) u) else pt 1
  mul radius (add (add (mul pi (exp (mul (pt (-1)) u))) (mul (mul (add (pt (1/2)) e) g) integral))
    (div (mul (mul (pt 2) e) jump) u))

/-- A consecutive segment of the geometric partition. -/
def segment (G : Grid) (three : Bool) (start : ℕ) : ℕ → B
  | 0 => pt 0
  | n+1 => add (segment G three start n) (cell G three (start+n))

def checkSegment (G : Grid) (t : ℕ × ℕ × ℕ × ℕ) : Bool :=
  below (segment G false t.1 t.2.1) ((t.2.2.1:ℚ)/10^72) &&
    below (segment G true t.1 t.2.1) ((t.2.2.2:ℚ)/10^72)

end Sarkozy.RecordInduction.Selected.StagePrice.Cells
