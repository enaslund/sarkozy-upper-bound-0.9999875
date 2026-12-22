module
public import Supplement.PhysicalUpperLineDenseLRNeighbors
public import Supplement.PhysicalUpperLineDenseLowArmMass

/-! The complete LR arm prices follow from the row and column neighborhoods of the occupied mask. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.LR
open Finset Sarkozy.Extraction Sarkozy.ExtractionK
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

private def family (U : I→Finset I) (j : I) := (U j).powerset.filter fun S=>2≤S.card
private def budget (U : I→Finset I) (g : Finset I→ℚ) := ∑ j,∑ S∈family U j,g S

private theorem charge (D : Insertion.Coeff) (U : I→Finset I)
    (sub : ∀ j, Arms.neighbors D j⊆U j) (unit : ∀ i j,|D i j|≤1)
    (g : Finset I→ℚ) (nonneg : ∀ S,0≤g S) :
    (∑ j,∑ S∈Arms.sets D j, |Arms.coeff D j S| * g S) ≤ budget U g := by
  apply sum_le_sum
  intro j _
  have ss : Arms.sets D j⊆family U j := by
    intro S h
    obtain ⟨t,c⟩:=mem_filter.mp h
    exact mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp t).trans (sub j)),c⟩
  have term (S) : |Arms.coeff D j S|≤1 := by
    rw [Arms.coeff,abs_prod]
    exact prod_le_one₀ (fun _ _=>abs_nonneg _) (fun i _=>unit i j)
  have point (S) : |Arms.coeff D j S| * g S≤g S := (mul_le_mul_of_nonneg_right (term S) (nonneg S)).trans_eq (one_mul _)
  exact (sum_le_sum (fun S _=>point S)).trans (sum_le_sum_of_subset_of_nonneg ss (fun S _ _=>nonneg S))

private theorem prices : ∀ b : Bool,
    budget (if b then rowAdj else colAdj) (fun S=>(Arms.dfee S:ℚ))≤226 ∧
    budget (if b then rowAdj else colAdj) (fun _=>1)≤213 := by decide +kernel

private theorem both (D : Insertion.Coeff) (b : Bool) (unit : ∀ i j,|D i j|≤1)
    (sub : ∀ j,Arms.neighbors D j⊆(if b then rowAdj else colAdj) j) :
    Arms.cost D≤226 ∧ Arms.massCost D≤213 := by
  have a:=charge D _ sub unit (fun S=>(Arms.dfee S:ℚ)) (fun _=>Nat.cast_nonneg _)
  have z:=charge D _ sub unit (fun _=>1) (fun _=>zero_le_one)
  exact ⟨a.trans (prices b).1,by simpa only [Arms.massCost,mul_one] using z.trans (prices b).2⟩

theorem arm_gate (a : Fin 4) : Arms.cost (component 0 a)≤226 ∧ Arms.cost (Arms.transpose (component 0 a))≤226 ∧
    Arms.massCost (component 0 a)+Arms.massCost (Arms.transpose (component 0 a))≤426 := by
  let D:=component 0 a
  have f:=both D false (Insertion.External.component_unit 0 a) (by
    intro j i h
    have nz : D i j≠0 := (mem_filter.mp h).2
    have edge : (i,j)∈base := Forest.subset 0 a (mem_filter.mpr ⟨mem_univ _,nz⟩)
    change i∈colAdj j
    rw [colAdj_ok]
    exact mem_filter.mpr ⟨mem_univ _,edge⟩)
  have t:=both (Arms.transpose D) true (fun i j=>by simpa only [Arms.transpose,abs_neg] using (Insertion.External.component_unit 0 a j i)) (by
    intro j i h
    have nz : D j i≠0 := by simpa only [Arms.transpose,neg_ne_zero] using (mem_filter.mp h).2
    have edge : (j,i)∈base := Forest.subset 0 a (mem_filter.mpr ⟨mem_univ _,nz⟩)
    change i∈rowAdj j
    rw [rowAdj_ok]
    exact mem_filter.mpr ⟨mem_univ _,edge⟩)
  exact ⟨f.1,t.1,(add_le_add f.2 t.2).trans_eq (by norm_num)⟩
end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.LR
