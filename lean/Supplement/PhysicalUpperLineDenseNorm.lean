module

public import Supplement.PhysicalUpperLineDenseStars
public import Sarkozy.UpperReference.ObservedNorm

/-! A pair of rational Schur tests bounds the Hermitian coefficient matrix
of the three dense merge choices on arbitrary complex feature vectors. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge
open Finset Matrix Sarkozy.SpectralD.StarMatrix Sarkozy.UpperReference.Observed Sarkozy.SpectralC Nine.Soft
open scoped BigOperators ComplexConjugate ComplexOrder
variable {n : ℕ}

def signQ (s : Bool) : ℚ := if s then 1 else -1

noncomputable def Y (D : Data n) (skew : Bool) : Matrix (Fin n) (Fin n) ℂ := fun i j =>
  if skew then (((D.delta i j+D.delta j i)/2:ℚ):ℂ)
  else Complex.I*(((D.delta i j-D.delta j i)/2:ℚ):ℂ)

noncomputable def B (D : Data n) (skew : Bool) : Matrix (Fin n) (supports (Fin n)) ℂ :=
  fun i S => ((leaf D skew i S.val:ℚ):ℂ)

private theorem gram_sym (D : Data n) (skew : Bool) (i j : (Fin n)) : gram D skew i j=gram D skew j i := by
  rw [gram_eq,gram_eq]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem B_gram (D : Data n) (skew : Bool) (i j : (Fin n)) : (B D skew*(B D skew)ᴴ) i j = ((gram D skew i j:ℚ):ℂ) := by
  rw [gram_eq]
  simp only [mul_apply,conjTranspose_apply,B,star_ratCast,Rat.cast_sum,Rat.cast_mul]
  rw [sum_coe_sort (supports (Fin n)) (fun S => (leaf D skew i S:ℂ)*(leaf D skew j S:ℂ))]

theorem Y_hermitian (D : Data n) (skew : Bool) : (Y D skew).IsHermitian := by
  ext i j
  cases skew <;> simp [Y,conjTranspose_apply,RCLike.star_def,Complex.conj_I] <;> ring

noncomputable def testMatrix (D : Data n) (k : ℚ) (skew sign : Bool) : Matrix (Fin n) (Fin n) ℂ := fun i j =>
  (((if i=j then k else 0)-gram D skew i j / k : ℚ):ℂ) + (signQ sign:ℂ)*Y D skew i j

theorem test_hermitian (D : Data n) (k : ℚ) (skew sign : Bool) : (testMatrix D k skew sign).IsHermitian := by
  ext i j
  have h := congrFun₂ (Y_hermitian D skew) i j
  change star (Y D skew j i)=_ at h
  simp only [testMatrix,conjTranspose_apply,star_add,star_mul,star_ratCast,h,gram_sym D skew j i]
  by_cases e : j=i
  · subst j; ring
  · simp only [e,Ne.symm e,ite_false]; ring

theorem test_entries (D : Data n) (k : ℚ) (skew sign : Bool) (a b : Fin (2*n)) :
    ((PSD.entry (realTest D k skew sign) a b:ℚ):ℝ)=
      PSD.realifyEntry (testMatrix D k skew sign) (finProdFinEquiv.symm a) (finProdFinEquiv.symm b) := by
  let E : Fin 2 × (Fin n) ≃ Fin (2*n) := finProdFinEquiv
  obtain ⟨⟨l,i⟩,rfl⟩ := E.surjective a
  obtain ⟨⟨m,j⟩,rfl⟩ := E.surjective b
  change _=PSD.realifyEntry _ (E.symm (E (l,i))) (E.symm (E (m,j)))
  rw [E.symm_apply_apply,E.symm_apply_apply]
  have eq (c : Fin 2 × (Fin n)) : finProdFinEquiv.symm (E c)=c := E.symm_apply_apply c
  simp only [realTest,schurTable,PSD.entry,Vector.getElem_ofFn,eq]
  by_cases hij : i=j <;> cases skew <;> fin_cases l <;> fin_cases m <;>
    norm_num [PSD.realifyEntry,testMatrix,Y,signQ,Data.delta,hij,Complex.mul_re,Complex.mul_im] <;>
    split <;> norm_num <;> ring

theorem test_positive (D : Data n) (k : ℚ) (skew sign : Bool) (h : PSD.check (realTest D k skew sign)=true) :
    (testMatrix D k skew sign).PosSemidef :=
  PSD.positive_of_realified _ _ (test_hermitian D k skew sign) (test_entries D k skew sign) h

noncomputable def full (D : Data n) (skew : Bool) : Matrix ((Fin n) ⊕ (supports (Fin n))) ((Fin n) ⊕ (supports (Fin n))) ℂ :=
  fromBlocks (Y D skew) (B D skew) (B D skew)ᴴ 0

theorem squared_of_positive (D : Data n) (k : ℚ) (skew sign : Bool) (hk : 0<k)
    (h : (testMatrix D k skew sign).PosSemidef) :
    (((((k:ℂ)^2) • (1 : Matrix (Fin n) (Fin n) ℂ)) - B D skew*(B D skew)ᴴ) +
      ((signQ sign:ℂ)*(k:ℂ)) • Y D skew).PosSemidef := by
  have kn : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have kp : (0:ℂ) ≤ (k:ℂ) := by
    apply Complex.nonneg_iff.mpr
    simpa using (show (0:ℝ) ≤ (k:ℝ) by exact_mod_cast hk.le)
  have hp := h.smul kp
  convert hp using 1
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,B_gram,testMatrix,Matrix.one_apply]
  push_cast
  split_ifs <;> (push_cast; field_simp)
  simp

/-- The full singleton and higher-star blocks on the shared feature space. -/
theorem norm_from_positive (D : Data n) (k : ℚ) (skew : Bool) (hk : 0<k)
    (checks : ∀ sign,(testMatrix D k skew sign).PosSemidef) :
    NormLe (fun i j => full D skew i j) (k:ℝ) := by
  have hH : (full D skew).IsHermitian := Matrix.IsHermitian.fromBlocks
    (Y_hermitian D skew) (by simp) Matrix.isHermitian_zero
  have hr : 0<(k:ℝ) := by exact_mod_cast hk
  have tests := gates_of_tests (Y D skew) (B D skew) hr
  have minus := squared_of_positive D k skew false hk (checks false)
  have plus := squared_of_positive D k skew true hk (checks true)
  simp only [signQ,Bool.false_eq_true,ite_false,Rat.cast_neg,Rat.cast_one,neg_one_mul,neg_smul,←sub_eq_add_neg] at minus
  simp only [signQ,ite_true,Rat.cast_one,one_mul] at plus
  obtain ⟨hm,hp⟩ := tests (by simpa using minus) (by simpa using plus)
  exact normLe_of_gates _ hH hr.le hm hp

theorem norm_from_checks (D : Data n) (k : ℚ) (skew : Bool) (hk : 0<k)
    (checks : ∀ sign,PSD.check (realTest D k skew sign)=true) :
    NormLe (fun i j=>full D skew i j) (k:ℝ) :=
  norm_from_positive D k skew hk (fun s=>test_positive D k skew s (checks s))

end Sarkozy.RecordInduction.UpperRepair.DenseMerge
