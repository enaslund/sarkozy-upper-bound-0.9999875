module

public import Supplement.PhysicalUpperSoftNineStars

/-! The four rational star gates for the physical DD pattern (2, 2). -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.DD22
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

theorem gate_false_false : PSD.check (realTest (old 0) (new (k:=0) ((2:Fin 3),(2:Fin 3)))
    (cap 0 false) false false) = true := by decide +kernel

theorem gate_false_true : PSD.check (realTest (old 0) (new (k:=0) ((2:Fin 3),(2:Fin 3)))
    (cap 0 false) false true) = true := by decide +kernel

theorem gate_true_false : PSD.check (realTest (old 0) (new (k:=0) ((2:Fin 3),(2:Fin 3)))
    (cap 0 true) true false) = true := by decide +kernel

theorem gate_true_true : PSD.check (realTest (old 0) (new (k:=0) ((2:Fin 3),(2:Fin 3)))
    (cap 0 true) true true) = true := by decide +kernel

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.DD22
