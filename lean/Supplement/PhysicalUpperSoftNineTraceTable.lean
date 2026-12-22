module

public import Supplement.PhysicalUpperSoftNineTraceCoefficients

/-! Exact normalizer and centered marginal coefficients in the old and new
channels. Sum and maximum combine the two orientations used by the paper. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
open Sarkozy.UpperComparison
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

def traceSummary (D : Coeff) : ℚ × ℚ × ℚ :=
  let T : Coeff := fun i j => D j i
  let left := coefficientPrice D false
  let right := coefficientPrice T false
  (coefficientPrice D true+coefficientPrice T true,left+right,max left right)

def oldTraceTable (k : Fin 3) : ℚ × ℚ × ℚ := if k=0 then (24,8,4) else (12,0,0)

def newTraceTable (k : Fin 3) : ℚ × ℚ × ℚ :=
  ![(1519/80,712101/64000,516057/64000),(1623/100,5181/400,5181/400),(272/25,289/100,289/200)] k

theorem old_trace_coefficients (k : Fin 3) : traceSummary (old k)=oldTraceTable k := by
  fin_cases k <;> decide +kernel

theorem new_trace_coefficients (k : Fin 3) (φ : Pat (st k)) :
    upperFate (ordinary (st k) φ)=.changed → traceSummary (new φ)=newTraceTable k := by
  fin_cases k
  · rcases φ with ⟨a,b⟩
    change Fin 3 at a
    change Fin 3 at b
    fin_cases a <;> fin_cases b <;> decide +kernel
  · rcases φ with ⟨a,b⟩
    change Fin 3 at a
    change Fin 2 at b
    fin_cases a <;> fin_cases b <;> decide +kernel
  · rcases φ with ⟨a,b⟩
    change Fin 2 at a
    change Fin 3 at b
    fin_cases a <;> fin_cases b <;> decide +kernel

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
