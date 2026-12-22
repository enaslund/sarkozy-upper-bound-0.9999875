module

public import Supplement.SelectedOrdinaryCompressedTable

/-! Kernel replay of the disjoint cylinders whose first edge lies in column 4. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
open Finset
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem fee_Match04_0 : groupSum false (0,4)=expected false (0,4) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Match04_1 : groupSum false (1,4)=expected false (1,4) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Match04_8 : groupSum false (8,4)=expected false (8,4) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Match04_9 : groupSum false (9,4)=expected false (9,4) := by
  rw [Bits.group_eq]
  decide +kernel

theorem check_Match04 : ∀i : I,(i,4)∈physical false → groupSum false (i,4)=expected false (i,4) := by
  intro i
  fin_cases i
  · exact fun _=>fee_Match04_0
  · exact fun _=>fee_Match04_1
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact fun _=>fee_Match04_8
  · exact fun _=>fee_Match04_9
  · decide +kernel
  · decide +kernel

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
