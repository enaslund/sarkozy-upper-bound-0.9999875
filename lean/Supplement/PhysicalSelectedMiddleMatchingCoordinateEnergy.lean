module

public import Supplement.PhysicalSelectedMiddleMatchingPairOrder

/-! The unweighted analysis frame on the actual physical paired half law,
available for any common suborbit of the six physical chambers. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Sarkozy.PartV Sarkozy.BlockSpecPaper Sarkozy.CancellationSteps Sarkozy.MainAnchor Sarkozy.FirstStagePaper
  Sarkozy.TheoremC Sarkozy.OpsFeature MatchingPair
open scoped BigOperators

set_option synthInstance.maxSize 1024
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

private theorem nonneg_half (w : Target.Weil) (b : Blk) (s : Bool) (f : Half b→ℝ) (h : ∀x,0≤f x) :
    0≤halfE w b (orientation s) f := by
  rw [chart_expectation]
  exact E_nonneg b fun _=>h _

private theorem pair_cauchy (w : Target.Weil) {b c : Blk} (s t : Bool) (f g : Half b→Half c→ℝ) :
    pairE w s t (fun x y=>f x y*g x y)^2 ≤ pairE w s t (fun x y=>f x y^2)*pairE w s t (fun x y=>g x y^2) := by
  have flat (f : Half b→Half c→ℝ) : pairE w s t f=∑z : MatchingPair.Triple b×MatchingPair.Triple c,
      (mEB z.1*mEB z.2)*f (chartPlace b s z.1) (chartPlace c t z.2) := by
    unfold pairE
    simp only [chart_expectation,E,mul_sum,Fintype.sum_prod_type,mul_assoc]
  rw [flat,flat,flat]
  exact Sarkozy.DensityUpgrade.strongF_weighted_cs (fun z : MatchingPair.Triple b×MatchingPair.Triple c=>mEB z.1*mEB z.2)
    (fun z=>mul_nonneg (nonneg_density b z.1) (nonneg_density c z.2)) (fun z=>f _ _) (fun z=>g _ _)

theorem coordinate_nonneg (w : Target.Weil) {b c : Blk} (s t : Bool) (F : Half b→Half c→ℝ) (i j : Fin 3) :
    0≤coordinateEnergy w s t F i j := by
  unfold coordinateEnergy labelsE
  apply base_positive
  intro u
  apply base_positive
  exact fun _=>sq_nonneg _

theorem coordinate_frame (w : Target.Weil) {b c : Blk} (s t : Bool) (F : Half b→Half c→ℝ) :
    (∑i,∑j,coordinateEnergy w s t F i j) ≤ frame^2*pairE w s t (fun x y=>F x y^2) := by
  let f i j:=adjoint w s t i j F
  let S (x : Half b) (y : Half c) := ∑i,∑j,f i j (chartRead b s i x) (chartRead c t j y)
  let H:=∑i,∑j,coordinateEnergy w s t F i j
  have hh i j := adjoint_centered w s t i j F
  have hFr : pairE w s t (fun x y=>S x y^2)≤frame^2*H := by
    have he i j : E b (fun x=>E c (fun y=>f i j (coord b i x) (coord c j y)^2))=coordinateEnergy w s t F i j := by
      rw [coordinateEnergy,←labels_read w s t i j]
      simp only [pairE,chart_expectation,chart_read_place,f]
    have h := pair_frame b c f (fun i j=>(hh i j).1) (fun i j=>(hh i j).2)
    simp only [he] at h
    simpa only [S,pairE,chart_expectation,chart_read_place,H] using h
  have hR : pairE w s t (fun x y=>F x y*S x y)=H := by
    simp only [S,mul_sum,pair_sum,H]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    have hr:=adjoint_replay w s t i j F (f i j) (hh i j).1 (hh i j).2
    simpa only [f,coordinateEnergy,pow_two] using hr.symm
  have hn : 0≤pairE w s t (fun x y=>F x y^2) := nonneg_half w b s _ fun x=>nonneg_half w c t _ fun _=>sq_nonneg _
  have h:=pair_cauchy w s t F S
  rw [hR,pow_two] at h
  have hp : H*H≤(frame^2*pairE w s t (fun x y=>F x y^2))*H :=
    h.trans ((mul_le_mul_of_nonneg_left hFr hn).trans_eq (by ring))
  by_cases hP : 0<H
  · exact le_of_mul_le_mul_right hp hP
  · exact (le_of_not_gt hP).trans (mul_nonneg (sq_nonneg _) hn)

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
