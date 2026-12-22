module

public import Supplement.FarBandPlan

/-! A subtotal witness prices a consecutive group of cells in one recorded run.
The five ceilings are integers in units of 10⁻⁷⁸. -/

@[expose] public section

namespace Sarkozy.RecordInduction.ChargeIntervals.Fixed

structure FarPiece where
  start : ℕ
  len : ℕ
  previous : ℕ
  card : ℕ
  cap3 : ℕ
  cap4 : ℕ
  cap5 : ℕ
  cap6 : ℕ
  cap7 : ℕ
  deriving Inhabited

def FarPiece.cap (p : FarPiece) : ℕ → ℕ
  | 3 => p.cap3
  | 4 => p.cap4
  | 5 => p.cap5
  | 6 => p.cap6
  | 7 => p.cap7
  | _ => 0

def farUnits : ℕ := 10^78

def farPriceOK (b : ℕ) (p : FarPiece) : Bool :=
  (List.range 5).all fun i =>
    below (farBlock b p.previous p.card (i+3) p.start p.len) ((p.cap (i+3) : ℚ) / farUnits)

def farKey (f : Fin 9) : Fin 310 := ⟨301+f.val, by omega⟩

end Sarkozy.RecordInduction.ChargeIntervals.Fixed
