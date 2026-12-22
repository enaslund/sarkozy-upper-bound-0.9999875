module

public import Supplement.SelectedOrdinaryCompressedTable

/-! Kernel replay of the disjoint cylinders whose first edge lies in column 5. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
open Finset
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem fee_Match05_0 : groupSum false (0,5)=expected false (0,5) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Match05_1 : groupSum false (1,5)=expected false (1,5) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Match05_8 : groupSum false (8,5)=expected false (8,5) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Match05_9 : groupSum false (9,5)=expected false (9,5) := by
  rw [Bits.group_eq]
  decide +kernel

theorem check_Match05 : ∀i : I,(i,5)∈physical false → groupSum false (i,5)=expected false (i,5) := by
  intro i
  fin_cases i
  · exact fun _=>fee_Match05_0
  · exact fun _=>fee_Match05_1
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact fun _=>fee_Match05_8
  · exact fun _=>fee_Match05_9
  · decide +kernel
  · decide +kernel

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
