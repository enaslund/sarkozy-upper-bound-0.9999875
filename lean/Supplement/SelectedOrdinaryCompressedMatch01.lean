module

public import Supplement.SelectedOrdinaryCompressedTable

/-! Kernel replay of the disjoint cylinders whose first edge lies in column 1. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
open Finset
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem fee_Match01_4 : groupSum false (4,1)=expected false (4,1) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Match01_5 : groupSum false (5,1)=expected false (5,1) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Match01_8 : groupSum false (8,1)=expected false (8,1) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Match01_9 : groupSum false (9,1)=expected false (9,1) := by
  rw [Bits.group_eq]
  decide +kernel

theorem check_Match01 : ∀i : I,(i,1)∈physical false → groupSum false (i,1)=expected false (i,1) := by
  intro i
  fin_cases i
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact fun _=>fee_Match01_4
  · exact fun _=>fee_Match01_5
  · decide +kernel
  · decide +kernel
  · exact fun _=>fee_Match01_8
  · exact fun _=>fee_Match01_9
  · decide +kernel
  · decide +kernel

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
