module

public import Supplement.SelectedOrdinaryColumnData
public import Supplement.SelectedOrdinaryMarginalFibres

/-! Last-coordinate strands of a single signed physical column. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Column
open Finset Sarkozy.Target Sarkozy.SecondOrder Sarkozy.Labellings Marginal
variable {p : ℕ} [Fact p.Prime]

noncomputable def strand (d : Bool×I) (b x : Flat p) (i : I) : ℝ :=
  ∑T∈Marginal.group i,(coeff d T:ℝ)*tau p (roots b x i T) (x i)

theorem strand_at (d : Bool×I) (b x : Flat p) (i : I) (z : ZMod p) :
    strand d b (Function.update x i z) i=∑T : Marginal.group i,(coeff d T.val:ℝ)*tau p (roots b x i T.val) z := by
  simp only [strand,roots_update,Function.update_self]
  exact (sum_coe_sort (Marginal.group i) (fun T=>(coeff d T:ℝ)*tau p (roots b x i T) z)).symm

theorem depends (d : Bool×I) (b : Flat p) (i : I) (x y : Flat p) (h : ∀j,j ≤ i → x j=y j) :
    strand d b x i=strand d b y i := by
  apply sum_congr rfl
  intro T hT
  have eq : roots b x i T=roots b y i T := by
    apply image_congr
    rintro (j|j) hj
    · rfl
    · exact h j (le_pivot hT (mem_of_mem_erase hj))
  rw [eq,h i le_rfl]

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Column
