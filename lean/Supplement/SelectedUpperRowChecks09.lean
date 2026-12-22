module

public import Supplement.SelectedUpperRowData

@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem checks09 : ∀ j : Fin 31, Check ⟨279+j.val,by omega⟩ := by decide +kernel

end Sarkozy.RecordInduction.UpperPrime.JointRows
