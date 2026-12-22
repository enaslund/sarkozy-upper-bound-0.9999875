module

public import Supplement.PhysicalSelectedMiddleMatchingPairCharts

/-! The invariant cap for the two reserved matching records of §23 on
their physical block half laws. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair.MatchingPair
open Finset Sarkozy.PartV Sarkozy.BlockSpecPaper Sarkozy.FirstStagePaper Sarkozy.CancellationSteps
  Sarkozy.MainAnchor Sarkozy.ClassData

/-- Squared norm bound for the weighted analysis/synthesis frame on the
genuine product of the two matching half laws. The features may depend
jointly on both whole prime blocks and are centered in each label. -/
theorem physical_pair_cap (w : Target.Weil) (b c : Blk) (s t : Bool)
    (f : Fin 3→Fin 3→Label b→Label c→ℝ)
    (hl : ∀ i j v, base b (fun u=>f i j u v)=0)
    (hr : ∀ i j u, base c (f i j u)=0) :
    halfE w b (orientation s) (fun x=>halfE w c (orientation t) (fun y=>
      (∑ i,∑ j,Real.sqrt (chamberWeight s t i j:ℝ) *
        f i j (chartRead b s i x) (chartRead c t j y))^2)) ≤
      (capQ (classIndex s t):ℝ)*∑i,∑j,halfE w b (orientation s) (fun x=>halfE w c (orientation t)
        (fun y=>f i j (chartRead b s i x) (chartRead c t j y)^2)) := by
  simp_rw [chart_expectation,chart_read_place]
  let W (i j : Fin 3) := (chamberWeight s t i j:ℝ)
  let q (i j : Fin 3) := E b (fun x=>E c (fun y=>f i j (coord b i x) (coord c j y)^2))
  have hW i j : 0≤W i j := (Rat.cast_nonneg.mpr (chamberWeight_nonneg s t i j))
  have hq i j : 0≤q i j := E_nonneg b (fun x=>E_nonneg c (fun y=>sq_nonneg _))
  have hcap i j : frame^2*W i j≤(capQ (classIndex s t):ℝ) := by
    have h := (Rat.cast_le (K:=ℝ)).mpr (exact_pair.2.2 s t i j)
    push_cast [gammaQ] at h
    exact h
  let g (i j : Fin 3) (u : Label b) (v : Label c) := Real.sqrt (W i j)*f i j u v
  have hp := pair_frame b c g (fun i j v=>by simp only [g,base_mul,hl,mul_zero])
    (fun i j u=>by simp only [g,base_mul,hr,mul_zero])
  have he i j : E b (fun x=>E c (fun y=>g i j (coord b i x) (coord c j y)^2))=W i j*q i j := by
    simp only [g,q,mul_pow,Real.sq_sqrt (hW i j),E_mul]
  simp_rw [he] at hp
  apply hp.trans
  change frame^2*∑i,∑j,W i j*q i j ≤ (capQ (classIndex s t):ℝ)*∑i,∑j,q i j
  simp only [mul_sum,←mul_assoc]
  exact sum_le_sum fun i _=>sum_le_sum fun j _=>mul_le_mul_of_nonneg_right (hcap i j) (hq i j)

end Sarkozy.RecordInduction.Selected.Repair.MatchingPair
