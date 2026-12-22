module

public import Supplement.SelectedOrdinaryCompressedTable

/-! Kernel replay of the disjoint cylinders whose first edge lies in column 10. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
open Finset
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem fee_Fold10_0 : groupSum true (0,10)=expected true (0,10) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold10_1 : groupSum true (1,10)=expected true (1,10) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold10_2 : groupSum true (2,10)=expected true (2,10) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold10_3 : groupSum true (3,10)=expected true (3,10) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold10_8 : groupSum true (8,10)=expected true (8,10) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold10_9 : groupSum true (9,10)=expected true (9,10) := by
  rw [Bits.group_eq]
  decide +kernel

theorem check_Fold10 : ∀i : I,(i,10)∈physical true → groupSum true (i,10)=expected true (i,10) := by
  intro i
  fin_cases i
  · exact fun _=>fee_Fold10_0
  · exact fun _=>fee_Fold10_1
  · exact fun _=>fee_Fold10_2
  · exact fun _=>fee_Fold10_3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact fun _=>fee_Fold10_8
  · exact fun _=>fee_Fold10_9
  · decide +kernel
  · decide +kernel

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
