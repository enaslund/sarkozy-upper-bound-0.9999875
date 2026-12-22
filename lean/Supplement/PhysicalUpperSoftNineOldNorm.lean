module

public import Supplement.PhysicalUpperSoftNinePhase
public import Supplement.PhysicalUpperSoftNineOldTests

/-! The full, self-adjoint star operator of each original nine-site matrix
satisfies the cap four in §26a, including all higher stars. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
open Finset Sarkozy.SpectralD.StarMatrix Sarkozy.SpectralC
open scoped BigOperators ComplexConjugate

private theorem support_ne_empty (S : (supports I)) : S.val ≠ ∅ := by
  have hc := (mem_filter.mp S.property).2
  exact (card_pos.mp (show 0<S.val.card by omega)).ne_empty

private theorem old_matrix (D : Coeff) (a b : Keys) :
    matI (m0 zeroCoeffs D) (m1 zeroCoeffs D) a b = softM (fun i j => (D i j:ℝ)) a b := by
  cases a <;> cases b <;>
    simp [softM,softL,softR,m0,m1,matI,starM0,starM1,delta,leftQ,rightQ,zeroCoeffs,support_ne_empty]

/-- Symmetric and full coefficients coincide by antisymmetry of the physical signed entries. -/
theorem old_norm (k : Fin 3) : NormLe (softM (fun i j => (old k i j:ℝ))) 4 := by
  have he : ∀ i j, ((old k j i:ℚ):ℝ) = -((old k i j:ℚ):ℝ) := by
    intro i j
    exact_mod_cast old_antisymmetric k i j
  have eq : matI (symM (m0 zeroCoeffs (old k))) (skewM (m1 zeroCoeffs (old k))) =
      softM (fun i j => (old k i j:ℝ)) := by
    funext a b
    rw [matI_symM,old_matrix,old_matrix,softM_hermitian _ he]
    ring
  have h := symmetric_of_checks zeroCoeffs (old k) 4 (by norm_num) (old_checks k)
  simpa only [eq,Rat.cast_ofNat] using h

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
