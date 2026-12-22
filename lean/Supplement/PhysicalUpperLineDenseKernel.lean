module

public import Supplement.PhysicalUpperLineDensePhase

/-! The coefficient matrix is the star part of the sum of the physical
softened kernels, with the original kernel at signed weight minus one. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge
open Finset Sarkozy.SpectralD.StarMatrix Nine.Soft
open scoped BigOperators
variable {n p : ℕ} [Fact p.Prime]

noncomputable def mixtureStars (D : Data n) (x y : Fin n → ZMod p) : ℝ :=
  ∑ a,(D.factor a:ℝ)*softStarPart (fun i j => (PSD.entry (D.matrix a) i j:ℝ)) x y

private theorem weighted_sum {A B C : Type} [Fintype A] (T : Finset B) (S : Finset C)
    (w : A → ℝ) (m : A → B → C → ℝ) (z : B → C → ℝ) :
    (∑ a,w a*∑ i∈T,∑ j∈S,m a i j*z i j) =
      ∑ i∈T,∑ j∈S,(∑ a,w a*m a i j)*z i j := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun a _ => by ring

theorem mixture_kernel (D : Data n) :
    mixtureStars (p:=p) D=starPart (fun i j=>(D.delta i j:ℝ))
      (fun i S=>(leftQ D i S:ℝ)) (fun S i=>(rightQ D S i:ℝ)) (supports (Fin n)) := by
  funext x y
  unfold mixtureStars softStarPart starPart
  simp only [mul_add,sum_add_distrib,Data.delta,leftQ,rightQ,Rat.cast_sum,Rat.cast_mul,Rat.cast_prod]
  congr 1
  · congr 1
    · exact weighted_sum univ univ _ _ _
    · exact weighted_sum univ _ _ _ _
  · exact weighted_sum _ univ _ _ _

end Sarkozy.RecordInduction.UpperRepair.DenseMerge
