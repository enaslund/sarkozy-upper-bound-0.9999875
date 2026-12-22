module

public import Sarkozy.Certificates.Intervals
public import Sarkozy.AnalyticCells.ExpBounds

/-! Fixed-point parameters for replay of the low-band cell charges. -/
@[expose] public section

namespace Sarkozy.RecordInduction.ChargeIntervals

def grid : ℕ := 2^400
def halveCount : ℕ := 48
def divisor : ℕ := 2^halveCount
def smallError : ℚ := (1/(2^42 : ℚ))^8

end Sarkozy.RecordInduction.ChargeIntervals
