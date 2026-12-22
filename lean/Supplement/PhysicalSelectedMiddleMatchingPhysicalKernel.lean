module

public import Supplement.PhysicalSelectedMiddleMatchingLabelPaley
public import Supplement.PhysicalSelectedMiddleMatchingPairCharts

/-! The leading normalized matching form equals the sum of its two actual
crossed Paley-coordinate arrows, including the original E₁ chart convention. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Sarkozy.IndexSupport Sarkozy.Mixing Sarkozy.OpsFeature Sarkozy.NormBoundsPaper2
  Sarkozy.NormBoundsPaper3 Sarkozy.SignedGram Sarkozy.PartV Sarkozy.BlockSpecPaper Sarkozy.CancellationSteps
  Sarkozy.MainAnchor Sarkozy.FirstStagePaper MatchingPair
open scoped BigOperators

set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

abbrev Raw (b : Blk) := ∀k,MatchingStar.Triple (primes b k)

noncomputable def rawPlace (b : Blk) (s : Fin 2) (x : Raw b) : Half b :=
  hfE s (fun k=>(x k).1.1) (fun k=>(x k).1.2) (fun k=>(x k).2)

theorem half_raw (w : Target.Weil) (b : Blk) (s : Fin 2) (F : Half b→ℝ) :
    halfE w b s F=∑x : Raw b,prodW (fun k=>m3 (primes b k)) x*F (rawPlace b s x) := by
  rw [physical_expectation]
  symm
  let e : Raw b ≃ MatchingPair.Triple b := Equiv.piCongrRight fun _=>Equiv.prodAssoc _ _ _
  apply Fintype.sum_equiv e
  intro x
  have h : prodW (fun k=>m3 (primes b k)) x=mEB (e x) := prod_congr rfl fun k _=>m3_assoc (x k)
  rw [h]
  rfl

noncomputable def physicalKernel (b : Blk) (s : Bool) (x y : Half b) : ℝ :=
  ∑ i : Fin 2,labelKernel b (chartRead b s i.castSucc x) (chartRead b s (1-i).castSucc y)

private theorem read_raw (b : Blk) (s : Bool) (i : Fin 3) (x : Raw b) :
    chartRead b s i (rawPlace b (orientation s) x)=fun k=>![(x k).1.1,(x k).1.2,(x k).2] (chartIndex s i) := by
  let e : Raw b ≃ MatchingPair.Triple b := Equiv.piCongrRight fun _=>Equiv.prodAssoc _ _ _
  change read b (orientation s) (chartIndex s i) (place b (orientation s) (e x))=_
  rw [read_place]
  rfl

private theorem expand_raw (b : Blk) (s : Bool) (x y : Raw b) :
    physicalKernel b s (rawPlace b (orientation s) x) (rawPlace b (orientation s) y)=
      (∑k,crossKernel (x k) (y k))/radius b := by
  cases s <;>
    simp only [physicalKernel,Fin.sum_univ_two,read_raw,labelKernel,crossKernel,chC,chH,sum_add_distrib] <;>
    simp [chartIndex] <;> ring

/-- The signed density is the original matching singleton form on the two
independent copies of the genuine emitted half law. -/
theorem native_kernel (w : Target.Weil) (b : Blk) (s : Bool) (F G : Half b→ℝ) :
    nativeLead b (orientation s) F G/radius b=
      halfE w b (orientation s) (fun x=>halfE w b (orientation s) (fun y=>F x*G y*physicalKernel b s x y)) := by
  unfold nativeLead
  rw [actual_block_kernel (primes b) (fun k=>(show 3≤19951587 by decide).trans (physical_prime_floor b k))
    (fun k=>(blockPrimes_mod_ge b k).1)]
  simp only [half_raw,expand_raw,div_eq_mul_inv,sum_mul,mul_sum]
  exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>by
    simp only [lift3,me,rawPlace]
    ring

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
