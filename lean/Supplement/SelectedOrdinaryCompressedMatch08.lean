module

public import Supplement.SelectedOrdinaryCompressedTable

/-! Kernel replay of the disjoint cylinders whose first edge lies in column 8. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
open Finset
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem fee_Match08_0 : groupSum false (0,8)=expected false (0,8) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Match08_1 : groupSum false (1,8)=expected false (1,8) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Match08_4 : groupSum false (4,8)=expected false (4,8) := by
  rw [Bits.group_eq]
  decide +kernel

theorem fee_Match08_5 : groupSum false (5,8)=expected false (5,8) := by
  rw [Bits.group_eq]
  decide +kernel

theorem check_Match08 : ∀i : I,(i,8)∈physical false → groupSum false (i,8)=expected false (i,8) := by
  intro i
  fin_cases i
  · exact fun _=>fee_Match08_0
  · exact fun _=>fee_Match08_1
  · decide +kernel
  · decide +kernel
  · exact fun _=>fee_Match08_4
  · exact fun _=>fee_Match08_5
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Compressed
