module

public import Supplement.SelectedOrdinaryCompressedTable

/-! Kernel replay of the disjoint cylinders whose first edge lies in column 3. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
open Finset
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem fee_Fold03_0 : groupSum true (0,3)=expected true (0,3) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold03_1 : groupSum true (1,3)=expected true (1,3) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold03_4 : groupSum true (4,3)=expected true (4,3) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold03_5 : groupSum true (5,3)=expected true (5,3) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold03_6 : groupSum true (6,3)=expected true (6,3) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Fold03_7 : groupSum true (7,3)=expected true (7,3) := by
  rw [Bits.group_eq]
  decide +kernel

theorem check_Fold03 : ∀i : I,(i,3)∈physical true → groupSum true (i,3)=expected true (i,3) := by
  intro i
  fin_cases i
  · exact fun _=>fee_Fold03_0
  · exact fun _=>fee_Fold03_1
  · decide +kernel
  · decide +kernel
  · exact fun _=>fee_Fold03_4
  · exact fun _=>fee_Fold03_5
  · exact fun _=>fee_Fold03_6
  · exact fun _=>fee_Fold03_7
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
