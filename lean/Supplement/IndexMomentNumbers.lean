module

public import Sarkozy.IndexCert.MomentCompute

/-! The integer majorant used for the finite index-price certificate. Its
numeric replay depends only on integer arithmetic and the residue-class
enumeration, independently of the analytic proof and the closing ledger. -/

@[expose] public section

namespace Sarkozy.RecordInduction.IndexMoment

/-- The polynomial obtained from the nine atanh terms with common coefficient
denominator `lcm(1,3,…,17) = 765765`. -/
def logPolynomial (x y : ℕ) : ℕ :=
  765765*y^16 + 255255*x^2*y^14 + 153153*x^4*y^12 +
    109395*x^6*y^10 + 85085*x^8*y^8 + 69615*x^10*y^6 +
    58905*x^12*y^4 + 51051*x^14*y^2 + 45045*x^16

def logNumerator (x y : ℕ) : ℕ :=
  2*x*((y^2-x^2)*logPolynomial x y + 765765*x^18)

def logDenominator (x y : ℕ) : ℕ := 765765*y^17*(y^2-x^2)

/-- Integer upper bound on the logarithm in units of `10⁻¹²`. -/
def logUnits (p : ℕ) : ℕ :=
  let a := 2 ^ p.log2
  let x := p - a
  let y := p + a
  p.log2 * 693147180800 +
    IndexCert.ceilDiv (10^12 * logNumerator x y) (logDenominator x y)

/-- The exponential argument has numerator `1814179 * min(16.9 * 10¹², logUnits p)`
and denominator `36000000000 * 10¹²`. -/
def expNumerator (p : ℕ) : ℕ := 1814179 * min 16900000000000 (logUnits p)
def expDenominator : ℕ := 36000000000 * 10^12

/-- Upper increment over one of the exponential majorant in units of `10⁻²⁴`. -/
def incrementUnits (p : ℕ) : ℕ :=
  let n := expNumerator p
  let d := expDenominator
  min (857 * 10^18) (IndexCert.ceilDiv
    (10^24 * (6*n*d^3 + 3*n^2*d^2 + n^3*d + 6*n^4)) (6*d^4))

/-- Integer upper price. The factor `10⁶` combines the ledger's `10¹⁸`
with the square-root denominator `10¹²`. -/
def integerPrice (p : ℕ) : ℕ :=
  let u := incrementUnits p
  let s := (p * (10^12)^2).sqrt + 1
  IndexCert.ceilDiv (10^6 * u * s) ((p-1)*10^24 - u)

end Sarkozy.RecordInduction.IndexMoment
