module

public import Supplement.PhysicalUpperLineDenseNorms
public import Sarkozy.SpectralD.StarMatrixNorm

/-! Identify the rational dense Schur certificates with the signed
Paley Fourier matrices, including the two phases on the skew block. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge
open Finset Matrix Sarkozy.SpectralD.StarMatrix Sarkozy.SpectralC Nine.Soft
open scoped ComplexConjugate BigOperators
variable {n : ℕ}
abbrev Keys (n : ℕ) := Fin n ⊕ (supports (Fin n))

def leftQ (D : Data n) (i : Fin n) (S : Finset (Fin n)) : ℚ :=
  ∑ a,D.factor a*∏ j ∈ S,PSD.entry (D.matrix a) i j
def rightQ (D : Data n) (S : Finset (Fin n)) (i : Fin n) : ℚ :=
  ∑ a,D.factor a*∏ j ∈ S,PSD.entry (D.matrix a) j i

theorem leaf_eq (D : Data n) (sk : Bool) (i : Fin n) (S : Finset (Fin n)) :
    leaf D sk i S=(rightQ D S i+(if sk then -1 else 1)*(-1)^S.card*leftQ D i S)/2 := by
  unfold leaf rightQ leftQ
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,Data.coeff,Data.vec,Bool.and_false,Bool.and_true,ite_true,prod_neg]
  cases sk <;> simp only [ite_false,Bool.false_eq_true,ite_true,one_mul,mul_sum,←sum_add_distrib,sum_div]
  all_goals exact sum_congr rfl fun a _ => by ring

noncomputable abbrev m0 (D : Data n) := starM0 (fun i S => (leftQ D i S:ℝ))
  (fun S i => (rightQ D S i:ℝ)) (supports (Fin n))
noncomputable abbrev m1 (D : Data n) := starM1 (fun i j => (D.delta i j:ℝ)) (supports (Fin n))

private noncomputable def phaseL : Keys n → ℂ := Sum.elim (fun _ => Complex.I) (fun _ => 1)
private noncomputable def phaseR : Keys n → ℂ := Sum.elim (fun _ => 1) (fun _ => Complex.I)

/-- Left and right diagonal phases of modulus one preserve the bilinear operator norm. -/
theorem phase_norm {K : Type} [Fintype K] (M : K → K → ℂ) (L R : K → ℂ) (k : ℝ)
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

theorem sym_entry (D : Data n) (i j : Keys n) :
    matI (symM (m0 D)) (skewM (m1 D)) i j = full D false i j := by
  cases i <;> cases j <;>
    simp [full,m0,m1,symM,skewM,matI,starM0,starM1,B,Y,leaf_eq]
  all_goals ring

private theorem skew_entry (D : Data n) (i j : Keys n) :
    matI (skewM (m0 D)) (symM (m1 D)) i j = phaseL i*full D true i j*phaseR j := by
  cases i <;> cases j <;>
    simp [full,m0,m1,symM,skewM,matI,starM0,starM1,B,Y,leaf_eq,phaseL,phaseR]
  all_goals ring_nf
  all_goals simp [Complex.I_sq]
  all_goals ring


theorem symmetric_norm (v : Fin 3) (vis : Bool) :
    let D := data v vis
    NormLe (matI (symM (m0 D)) (skewM (m1 D))) (cap v vis false:ℝ) := by
  intro D
  simpa only [funext fun i => funext fun j => sym_entry D i j] using coefficient_norm v vis false

theorem skew_norm (v : Fin 3) (vis : Bool) :
    let D := data v vis
    NormLe (matI (skewM (m0 D)) (symM (m1 D))) (cap v vis true:ℝ) := by
  intro D
  rw [funext fun i => funext fun j => skew_entry D i j]
  exact phase_norm _ _ _ _ (fun i => by cases i <;> simp [phaseL]) (fun i => by cases i <;> simp [phaseR])
    (coefficient_norm v vis true)

end Sarkozy.RecordInduction.UpperRepair.DenseMerge
