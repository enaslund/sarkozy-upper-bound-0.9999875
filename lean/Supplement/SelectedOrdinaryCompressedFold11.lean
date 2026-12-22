module

public import Supplement.SelectedOrdinaryCompressedTable

/-! Kernel replay of the disjoint cylinders whose first edge lies in column 11. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
open Finset
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem fee_Fold11_0 : groupSum true (0,11)=expected true (0,11) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold11_1 : groupSum true (1,11)=expected true (1,11) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold11_2 : groupSum true (2,11)=expected true (2,11) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold11_3 : groupSum true (3,11)=expected true (3,11) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold11_8 : groupSum true (8,11)=expected true (8,11) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold11_9 : groupSum true (9,11)=expected true (9,11) := by
  rw [Bits.group_eq]
  decide +kernel

theorem check_Fold11 : ∀i : I,(i,11)∈physical true → groupSum true (i,11)=expected true (i,11) := by
  intro i
  fin_cases i
  · exact fun _=>fee_Fold11_0
  · exact fun _=>fee_Fold11_1
  · exact fun _=>fee_Fold11_2
  · exact fun _=>fee_Fold11_3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact fun _=>fee_Fold11_8
  · exact fun _=>fee_Fold11_9
  · decide +kernel
  · decide +kernel

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
