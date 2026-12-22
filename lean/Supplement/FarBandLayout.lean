module

public import Supplement.FarBandData
public import Supplement.FarBandWitness

/-! The shape check ties each subtotal to its band, its recorded cardinality and
the preceding cell. The band comparison uses the existing published ceiling. -/

@[expose] public section

namespace Sarkozy.RecordInduction.ChargeIntervals.Fixed

open Sarkozy.PaperNumbers Sarkozy.HsumProof Sarkozy.NumericalFields

def aligned (k : Fin 310) : ℕ → List FarPiece → Bool
  | _, [] => true
  | start, p :: ps =>
    decide (p.start = start) && farChunkOK k start p.len p.card &&
    (decide (start = 0) || decide (runCard (farRuns k) (start-1) = p.previous)) &&
    aligned k (start+p.len) ps

def cells : List FarPiece → ℕ
  | [] => 0
  | p :: ps => p.len + cells ps

def ceilingSum (d : ℕ) : List FarPiece → ℕ
  | [] => 0
  | p :: ps => p.cap d + ceilingSum d ps

def farLayoutOK (k : Fin 310) (ps : List FarPiece) : Bool :=
  aligned k 0 ps && decide (cells ps = 128 * (farB' k - farB k)) &&
    (List.range 5).all fun idx =>
      decide ((ceilingSum (idx+3) ps : ℚ) / farUnits ≤ UpperPrice.chargeQ k (idx+3))

end Sarkozy.RecordInduction.ChargeIntervals.Fixed
