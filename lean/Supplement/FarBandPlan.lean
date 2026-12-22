module

public import Supplement.LowBandPlan
public import Supplement.ChargeFixedExp

/-! Fixed-point replay for a consecutive block of far-band cells with one
recorded cardinality. Every block uses its actual start and the preceding
cell's cardinality to initialize the boundary term. -/

@[expose] public section

namespace Sarkozy.RecordInduction.ChargeIntervals.Fixed

def logTwoDigits : ℚ :=
  69314718055994530941723212145817656807550013436025525412068000949339362196969471

def farLogLo : ℚ := (logTwoDigits - 1) / 10^80
def farLogHi : ℚ := (logTwoDigits + 2) / 10^80
def farLogTwo := bound farLogLo farLogHi

theorem fits_farLogTwo : Fits farLogTwo (Real.log 2) := by
  have hlo : below (exp (pt farLogLo)) 2 = true := by decide +kernel
  have hhi : above (exp (pt farLogHi)) 2 = true := by decide +kernel
  apply fits_bound
  · apply (Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)).mpr
    simpa using of_below (fits_exp (fits_point _)) hlo
  · apply (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)).mpr
    simpa using of_above (fits_exp (fits_point _)) hhi

def farLog (b j : ℕ) : B := mul (pt ((b : ℚ) + j/128)) farLogTwo

def farWidth : B := mul (pt (1/128)) farLogTwo

def farFade : B := exp (mul (pt (-1/2)) farWidth)

def farRate (n : ℕ) : B := pt (2*aQ*n)

/-- Shared quantities for one degree and one constant-cardinality run. -/
structure FarConfig where
  invN : B
  growth : B
  left : B
  right : B
  density : B
  edge : B

def farConfig (b n d : ℕ) : FarConfig :=
  let α := pt ((d : ℚ)/2-1)
  let z := mul α farWidth
  let fade := pow farFade (d-2)
  let frac := div (sub (pt 1) (mul (add (pt 1) z) fade)) z
  let err := div (pt (2411/5000000)) (farLog b 0)
  ⟨recip (pt n), exp (mul (farRate n) farWidth),
    div (sub (sub (pt 1) fade) frac) α, div frac α,
    add (pt (1/2)) err, mul (pt 2) err⟩

/-- At cell j, price uses the right endpoint, while the radius and reciprocal
use the left endpoint. Previous is the previous normalized price. -/
structure FarState where
  u : B
  invU : B
  radius : B
  price : B
  previous : B
  total : B

def farInitial (b prevN n start : ℕ) : FarState :=
  let u := farLog b start
  let radius := pow (exp (mul (pt (-1/8)) u)) 4
  let price := exp (mul (farRate n) (add u farWidth))
  let previous := if start = 0 then pt 0 else div (exp (mul (farRate prevN) u)) (pt prevN)
  ⟨u, recip u, radius, price, previous, pt 0⟩

def farStep (cfg : FarConfig) (d : ℕ) (s : FarState) : FarState :=
  let v := add s.u farWidth
  let invV := recip v
  let g := mul s.price cfg.invN
  let jump := pos (sub g s.previous)
  let restart := mul (mul s.price s.radius) s.radius
  let main := mul (mul cfg.density g) (add (mul cfg.left s.invU) (mul cfg.right invV))
  let boundary := mul (mul cfg.edge jump) s.invU
  let cost := mul (pow s.radius (d-2)) (add (add restart main) boundary)
  ⟨v, invV, mul s.radius farFade, mul s.price cfg.growth, g, add s.total cost⟩

def farAdvance (cfg : FarConfig) (d : ℕ) : ℕ → FarState → FarState
  | 0, s => s
  | len+1, s => farAdvance cfg d len (farStep cfg d s)

/-- Enclose the sum over `[start, start+len)`. `prevN` may differ from `n`
when the first cell is the start of a new recorded run. -/
def farBlock (b prevN n d start len : ℕ) : B :=
  (farAdvance (farConfig b n d) d len (farInitial b prevN n start)).total

end Sarkozy.RecordInduction.ChargeIntervals.Fixed
