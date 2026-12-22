module

public import Supplement.SelectedOrdinaryCompressedTable

/-! Kernel replay of the disjoint cylinders whose first edge lies in column 9. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
open Finset
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem fee_Match09_0 : groupSum false (0,9)=expected false (0,9) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Match09_1 : groupSum false (1,9)=expected false (1,9) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Match09_4 : groupSum false (4,9)=expected false (4,9) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Match09_5 : groupSum false (5,9)=expected false (5,9) := by
  rw [Bits.group_eq]
  decide +kernel

theorem check_Match09 : ∀i : I,(i,9)∈physical false → groupSum false (i,9)=expected false (i,9) := by
  intro i
  fin_cases i
  · exact fun _=>fee_Match09_0
  · exact fun _=>fee_Match09_1
  · decide +kernel
  · decide +kernel
  · exact fun _=>fee_Match09_4
  · exact fun _=>fee_Match09_5
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
