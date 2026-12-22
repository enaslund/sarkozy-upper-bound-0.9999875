module

public import Supplement.PhysicalUpperSoftNineStars
public import Mathlib.Analysis.Matrix.Hermitian

/-! A checked realified matrix supplies positivity of its complex Hermitian
form, on arbitrary complex tests at both Fourier phases. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.PSD
open Finset Matrix
open scoped ComplexOrder BigOperators
variable {n : ℕ}

def realifyEntry (M : Matrix (Fin n) (Fin n) ℂ) (a b : Fin 2 × Fin n) : ℝ :=
  if a.1=b.1 then (M a.2 b.2).re else if a.1=0 then -(M a.2 b.2).im else (M a.2 b.2).im

def realTestVector (z : Fin n → ℂ) (a : Fin 2 × Fin n) : ℝ :=
  if a.1=0 then (z a.2).re else (z a.2).im

private theorem split_sum (f : (Fin 2 × Fin n) → ℝ) :
    ∑ t : Fin (2*n), f (finProdFinEquiv.symm t) =
      ∑ i : Fin n, (f (0,i)+f (1,i)) := by
  rw [finProdFinEquiv.symm.sum_comp,Fintype.sum_prod_type,Fin.sum_univ_two,sum_add_distrib]

theorem realify_form (A : Table (2*n)) (M : Matrix (Fin n) (Fin n) ℂ)
    (entries : ∀ a b : Fin (2*n), ((entry A a b:ℚ):ℝ)=realifyEntry M (finProdFinEquiv.symm a) (finProdFinEquiv.symm b))
    (z : Fin n → ℂ) :
    form A (fun a => realTestVector z (finProdFinEquiv.symm a)) = (star z ⬝ᵥ (M *ᵥ z)).re := by
  unfold form
  simp_rw [entries]
  let T (a b : Fin 2 × Fin n) := realifyEntry M a b*realTestVector z a*realTestVector z b
  change (∑ a : Fin (2*n), ∑ b : Fin (2*n),T (finProdFinEquiv.symm a) (finProdFinEquiv.symm b))=_
  have inner (a : Fin 2 × Fin n) := split_sum (T a)
  simp_rw [inner]
  rw [split_sum (fun a => ∑ j : Fin n,(T a (0,j)+T a (1,j)))]
  simp only [dotProduct,Matrix.mulVec,mul_sum,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  norm_num [T,realifyEntry,realTestVector,Complex.mul_re,Complex.mul_im]
  ring

theorem positive_of_realified (A : Table (2*n)) (M : Matrix (Fin n) (Fin n) ℂ) (herm : M.IsHermitian)
    (entries : ∀ a b : Fin (2*n), ((entry A a b:ℚ):ℝ)=realifyEntry M (finProdFinEquiv.symm a) (finProdFinEquiv.symm b))
    (hc : check A=true) : M.PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨herm,fun z => Complex.nonneg_iff.mpr ⟨?_,(herm.im_star_dotProduct_mulVec_self z).symm⟩⟩
  rw [←realify_form A M entries z]
  exact sound _ hc _

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.PSD
