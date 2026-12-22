module

public import Supplement.PhysicalUpperSoftNineStars

/-! The four rational star gates for the physical DS pattern (2, 1). -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.DS21
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

theorem gate_false_false : PSD.check (realTest (old 1) (new (k:=1) ((2:Fin 3),(1:Fin 2)))
    (cap 1 false) false false) = true := by decide +kernel

theorem gate_false_true : PSD.check (realTest (old 1) (new (k:=1) ((2:Fin 3),(1:Fin 2)))
    (cap 1 false) false true) = true := by decide +kernel

theorem gate_true_false : PSD.check (realTest (old 1) (new (k:=1) ((2:Fin 3),(1:Fin 2)))
    (cap 1 true) true false) = true := by decide +kernel

theorem gate_true_true : PSD.check (realTest (old 1) (new (k:=1) ((2:Fin 3),(1:Fin 2)))
    (cap 1 true) true true) = true := by decide +kernel

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.DS21
