module

public import Supplement.PhysicalUpperSoftNineNorm
public import Sarkozy.SpectralD.StarMatrixNorm

/-! Identify the Hermitian Schur tests with the symmetric and skew forms
at the Paley Fourier phase in the shared feature dictionary. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
open Finset Matrix Sarkozy.SpectralD.StarMatrix Sarkozy.SpectralC
open scoped ComplexConjugate BigOperators
abbrev Keys := I ⊕ (supports I)

def leftQ (O N : Coeff) (i : I) (S : Finset I) : ℚ := (∏ a ∈ S,N i a)-∏ a ∈ S,O i a
def rightQ (O N : Coeff) (S : Finset I) (i : I) : ℚ := (∏ a ∈ S,N a i)-∏ a ∈ S,O a i

private theorem leaf_eq (O N : Coeff) (skew : Bool) (i : I) (S : Finset I) :
    leaf O N skew i S = (rightQ O N S i+(if skew then -1 else 1)*(-1)^S.card*leftQ O N i S)/2 := by
  cases skew <;> simp [leaf,coeff,vectors,Fin.sum_univ_four,leftQ,rightQ,Finset.prod_neg] <;> ring

noncomputable abbrev m0 (O N : Coeff) := starM0 (fun i S => (leftQ O N i S:ℝ))
  (fun S i => (rightQ O N S i:ℝ)) (supports I)
noncomputable abbrev m1 (O N : Coeff) := starM1 (fun i j => (delta O N i j:ℝ)) (supports I)

private noncomputable def phaseL : Keys → ℂ := Sum.elim (fun _ => Complex.I) (fun _ => 1)
private noncomputable def phaseR : Keys → ℂ := Sum.elim (fun _ => 1) (fun _ => Complex.I)

/-- Left and right diagonal phases of modulus one preserve the bilinear operator norm. -/
private theorem phase_norm {K : Type} [Fintype K] (M : K → K → ℂ) (L R : K → ℂ) (k : ℝ)
    (hl : ∀ i, ‖L i‖=1) (hr : ∀ i, ‖R i‖=1) (h : NormLe M k) :
    NormLe (fun i j => L i*M i j*R j) k := by
  intro x y
  have e : bform (fun i j => L i*M i j*R j) x y =
      bform M (fun i => conj (L i)*x i) (fun j => R j*y j) := by
    unfold bform
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [map_mul,Complex.conj_conj]
    ring
  rw [e]
  simpa only [vnorm,norm_mul,Complex.norm_conj,hl,hr,one_mul] using
    h (fun i => conj (L i)*x i) (fun j => R j*y j)

theorem sym_entry (O N : Coeff) (i j : Keys) :
    matI (symM (m0 O N)) (skewM (m1 O N)) i j = full O N false i j := by
  cases i <;> cases j <;>
    simp [full,m0,m1,symM,skewM,matI,starM0,starM1,B,Y,leaf_eq]
  all_goals ring

private theorem skew_entry (O N : Coeff) (i j : Keys) :
    matI (skewM (m0 O N)) (symM (m1 O N)) i j = phaseL i*full O N true i j*phaseR j := by
  cases i <;> cases j <;>
    simp [full,m0,m1,symM,skewM,matI,starM0,starM1,B,Y,leaf_eq,phaseL,phaseR]
  all_goals ring_nf
  all_goals simp [Complex.I_sq]
  all_goals ring

theorem symmetric_of_checks (O N : Coeff) (k : ℚ) (hk : 0<k)
    (checks : ∀ sign, PSD.check (realTest O N k false sign)=true) :
    NormLe (matI (symM (m0 O N)) (skewM (m1 O N))) (k:ℝ) := by
  simpa only [funext fun i => funext fun j => sym_entry O N i j] using norm_from_checks O N k false hk checks

theorem skew_of_checks (O N : Coeff) (k : ℚ) (hk : 0<k)
    (checks : ∀ sign, PSD.check (realTest O N k true sign)=true) :
    NormLe (matI (skewM (m0 O N)) (symM (m1 O N))) (k:ℝ) := by
  rw [funext fun i => funext fun j => skew_entry O N i j]
  exact phase_norm _ _ _ _ (fun i => by cases i <;> simp [phaseL]) (fun i => by cases i <;> simp [phaseR])
    (norm_from_checks O N k true hk checks)

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
