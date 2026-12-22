module

public import Supplement.PhysicalUpperStrictMatrices
public import Supplement.PhysicalUpperStrictLayer
public import Sarkozy.FiveType.JointBlocks

/-! Transport of independent prime laws between their injective charts and the
field tests used by the upper comparison. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Strict
open Finset Matrix Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.FiveType.Blocks Sarkozy.IndexSupport
open scoped BigOperators
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Independent pushforwards commute with forming the block law, even for
maps with nontrivial fibres. -/
theorem tensor_map_chart {A X : ι → Type} [∀ i,Fintype (A i)] [∀ i,Fintype (X i)]
    [∀ i,DecidableEq (X i)] {V : Type} [Fintype V] [DecidableEq V]
    (P : ∀ i, FiniteLaw (A i)) (E : ∀ i, A i → V → X i) :
    FiniteLaw.tensor (fun i => (P i).map (E i)) =
      (blockLaw P).map (fun z v i => E i (z i) v) := by
  classical
  apply law_ext
  intro y
  rw [tensor_weight]
  change (∏ i, ∑ a, if E i a = (fun v => y v i) then (P i).weight a else 0) =
    ∑ z : ∀ i,A i, if (fun v i => E i (z i) v)=y then (∏ i,(P i).weight (z i)) else 0
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.prod_ite_zero]
  congr 1
  apply propext
  exact ⟨fun h => funext fun v => funext fun i => congrFun (h i) v,
    fun h i => funext fun v => congrFun (congrFun h v) i⟩

def pairChart {A : ι → Type} : (∀ i,A i × A i) ≃ (∀ i,A i) × (∀ i,A i) where
  toFun z := (fun i => (z i).1,fun i => (z i).2)
  invFun z i := (z.1 i,z.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

theorem block_pair_matrix {A : ι → Type} [∀ i,Fintype (A i)]
    (P : ∀ i,FiniteLaw (A i × A i)) (f g : (∀ i,A i) → ℝ) :
    (blockLaw P).expect (fun z => f (fun i => (z i).1)*g (fun i => (z i).2)) =
      f ⬝ᵥ ((piKron (fun i => matrixOf (P i))) *ᵥ g) := by
  classical
  unfold FiniteLaw.expect
  rw [←pairChart.symm.sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [dotProduct,Matrix.mulVec,mul_sum,piKron_apply,blockLaw,matrixOf]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  change (∏ i,(P i).weight (x i,y i))*(f x*g y)=f x*((∏ i,(P i).weight (x i,y i))*g y)
  ring

theorem block_left_ip {A : ι → Type} [∀ i,Fintype (A i)] [∀ i,DecidableEq (A i)]
    (P : ∀ i,FiniteLaw (A i × A i)) (m : ∀ i,A i → ℝ)
    (hm : ∀ i a, (∑ b, (P i).weight (a,b))=m i a) (f : (∀ i,A i) → ℝ) :
    (blockLaw P).expect (fun z => f (fun i => (z i).1)*f (fun i => (z i).1)) =
      NormBoundsPaper2.ip m f f := by
  classical
  unfold FiniteLaw.expect
  rw [←pairChart.symm.sum_comp,Fintype.sum_prod_type]
  simp only [NormBoundsPaper2.ip,Matrix.mulVec_diagonal,dotProduct]
  refine sum_congr rfl fun x _ => ?_
  change (∑ y : ∀ i,A i,(∏ i,(P i).weight (x i,y i))*(f x*f x)) = f x*((∏ i,m i (x i))*f x)
  rw [←sum_mul,←Fintype.prod_sum (fun i b => (P i).weight (x i,b)),show (∏ i,∑ b,(P i).weight (x i,b))=∏ i,m i (x i) from
    prod_congr rfl fun i _ => hm i (x i)]
  ring

end Sarkozy.RecordInduction.UpperRepair.Nine.Strict
