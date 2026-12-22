module

public import Supplement.PhysicalUpperSoftNineRealification
public import Sarkozy.UpperReference.ObservedNorm

/-! The rational tests bound the complex signed star differences with every
old and new leaf support in the common dictionary. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
open Finset Matrix Sarkozy.SpectralD.StarMatrix Sarkozy.UpperReference.Observed
open scoped BigOperators ComplexConjugate ComplexOrder

def delta (O N : Coeff) (i j : I) : ℚ := N i j-O i j
def signQ (s : Bool) : ℚ := if s then 1 else -1

noncomputable def Y (O N : Coeff) (skew : Bool) : Matrix I I ℂ := fun i j =>
  if skew then (((delta O N i j+delta O N j i)/2:ℚ):ℂ)
  else Complex.I*(((delta O N i j-delta O N j i)/2:ℚ):ℂ)

noncomputable def B (O N : Coeff) (skew : Bool) : Matrix I (supports I) ℂ :=
  fun i S => ((leaf O N skew i S.val:ℚ):ℂ)

private theorem gram_sym (O N : Coeff) (skew : Bool) (i j : I) : gram O N skew i j=gram O N skew j i := by
  rw [gram_eq,gram_eq]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem B_gram (O N : Coeff) (skew : Bool) (i j : I) : (B O N skew*(B O N skew)ᴴ) i j = ((gram O N skew i j:ℚ):ℂ) := by
  rw [gram_eq]
  simp only [mul_apply,conjTranspose_apply,B,star_ratCast,Rat.cast_sum,Rat.cast_mul]
  rw [sum_coe_sort (supports I) (fun S => (leaf O N skew i S:ℂ)*(leaf O N skew j S:ℂ))]

theorem Y_hermitian (O N : Coeff) (skew : Bool) : (Y O N skew).IsHermitian := by
  ext i j
  cases skew <;> simp [Y,conjTranspose_apply,RCLike.star_def,Complex.conj_I] <;> ring

noncomputable def testMatrix (O N : Coeff) (k : ℚ) (skew sign : Bool) : Matrix I I ℂ := fun i j =>
  (((if i=j then k else 0)-gram O N skew i j / k : ℚ):ℂ) + (signQ sign:ℂ)*Y O N skew i j

theorem test_hermitian (O N : Coeff) (k : ℚ) (skew sign : Bool) : (testMatrix O N k skew sign).IsHermitian := by
  ext i j
  have h := congrFun₂ (Y_hermitian O N skew) i j
  change star (Y O N skew j i)=_ at h
  simp only [testMatrix,conjTranspose_apply,star_add,star_mul,star_ratCast,h,gram_sym O N skew j i]
  by_cases e : j=i
  · subst j; ring
  · simp only [e,Ne.symm e,ite_false]; ring

theorem test_entries (O N : Coeff) (k : ℚ) (skew sign : Bool) (a b : Fin 18) :
    ((PSD.entry (realTest O N k skew sign) a b:ℚ):ℝ)=
      PSD.realifyEntry (testMatrix O N k skew sign) (finProdFinEquiv.symm a) (finProdFinEquiv.symm b) := by
  let E : Fin 2 × I ≃ Fin 18 := finProdFinEquiv
  obtain ⟨⟨l,i⟩,rfl⟩ := E.surjective a
  obtain ⟨⟨m,j⟩,rfl⟩ := E.surjective b
  change _=PSD.realifyEntry _ (E.symm (E (l,i))) (E.symm (E (m,j)))
  rw [E.symm_apply_apply,E.symm_apply_apply]
  have eq (c : Fin 2 × I) : finProdFinEquiv.symm (E c)=c := E.symm_apply_apply c
  simp only [realTest,PSD.entry,Vector.getElem_ofFn,eq]
  by_cases hij : i=j <;> cases skew <;> fin_cases l <;> fin_cases m <;>
    norm_num [PSD.realifyEntry,testMatrix,Y,signQ,delta,hij,Complex.mul_re,Complex.mul_im] <;>
    split <;> norm_num <;> ring

theorem test_positive (O N : Coeff) (k : ℚ) (skew sign : Bool) (h : PSD.check (realTest O N k skew sign)=true) :
    (testMatrix O N k skew sign).PosSemidef :=
  PSD.positive_of_realified _ _ (test_hermitian O N k skew sign) (test_entries O N k skew sign) h

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
