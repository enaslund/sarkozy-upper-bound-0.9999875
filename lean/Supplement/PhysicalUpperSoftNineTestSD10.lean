module

public import Supplement.PhysicalUpperSoftNineStars

/-! The four rational star gates for the physical SD pattern (1, 0). -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.SD10
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

theorem gate_false_false : PSD.check (realTest (old 2) (new (k:=2) ((1:Fin 2),(0:Fin 3)))
    (cap 2 false) false false) = true := by decide +kernel

theorem gate_false_true : PSD.check (realTest (old 2) (new (k:=2) ((1:Fin 2),(0:Fin 3)))
    (cap 2 false) false true) = true := by decide +kernel

theorem gate_true_false : PSD.check (realTest (old 2) (new (k:=2) ((1:Fin 2),(0:Fin 3)))
    (cap 2 true) true false) = true := by decide +kernel

theorem gate_true_true : PSD.check (realTest (old 2) (new (k:=2) ((1:Fin 2),(0:Fin 3)))
    (cap 2 true) true true) = true := by decide +kernel

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.SD10
