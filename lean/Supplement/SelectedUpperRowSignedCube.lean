module

public import Supplement.SelectedUpperRowPathReference
public import Supplement.SelectedMiddleRootTiltNonstar
public import Supplement.SelectedUpperRowPathCompatibility

/-! A two-edge extraction for any signed triple kernel whose selected
nonstar mask belongs to the cycle's 51 verified masks. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.SignedCube
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.Labellings Sarkozy.Peyre
open Sarkozy.ExtractionK Sarkozy.Influence Sarkozy.PositiveRoots
open Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles Sarkozy.Extraction
variable {p : ℕ} [Fact p.Prime]

private noncomputable def twist (D : Fin 3 → Fin 3 → ℤ) (e : Fin 3×Fin 3) : ℝ :=
  chiR ((D e.1 e.2:ℤ):ZMod p)*chiR (Masks.sign (p:=p) e.1 e.2)

private theorem twist_abs (D : Fin 3 → Fin 3 → ℤ) (e : Fin 3×Fin 3) : |twist (p:=p) D e|≤1 := by
  rw [twist,abs_mul]
  exact (mul_le_mul (by simpa [one_mul] using Extraction.chiR_sign_mul_abs_le (1:ZMod p) ((D e.1 e.2:ℤ):ZMod p))
    (by simpa [one_mul] using Extraction.chiR_sign_mul_abs_le (1:ZMod p) (Masks.sign (p:=p) e.1 e.2)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

private theorem monomial_eq (D : Fin 3 → Fin 3 → ℤ) (S : Finset (Fin 3×Fin 3)) (x y : Fin 3 → ZMod p) :
    (∏ e∈S,chiPair D e x y)=(∏ e∈S,twist (p:=p) D e)*Masks.monomial S x y := by
  have old : Masks.monomial S x y=
      ∏ e∈S,chiR (Masks.sign e.1 e.2*(y e.2-x e.1)) := by
    unfold Masks.monomial Masks.cell
    let f := fun e : Fin 3×Fin 3=>chiR (Masks.sign e.1 e.2*(y e.2-x e.1))
    exact (Fintype.prod_prod_type (fun e=>if e∈S then f e else 1)).symm.trans (prod_ite_mem_eq S f)
  rw [old,←prod_mul_distrib]
  refine prod_congr rfl fun e _=>?_
  change chiR (_*_)=_*(chiR (_*_))
  simp only [twist,chiR_mul]
  have sym : Masks.sign (p:=p) e.1 e.2=1 ∨ Masks.sign (p:=p) e.1 e.2= -1 := by unfold Masks.sign;split <;> simp
  rcases chiR_sign sym with h|h <;> rw [h] <;> ring

theorem mask_form (μ : FiniteLaw (Fin 3 → ZMod p)) {t : ℝ} (t0 : 0≤t) (ht : ∀ x,μ.weight x≤t)
    (hp2 : p≠2) (D : Fin 3 → Fin 3 → ℤ) (S : Finset (Fin 3×Fin 3)) (hS : S∈Layer.masks51) :
    FormBound μ (fun x y=>∏ e∈S,chiPair D e x y) ((p:ℝ)^2*t) := by
  intro f g
  let V (u : (Fin 3 → ZMod p)→ℝ) (x) := μ.weight x*u x
  have norm (u : (Fin 3 → ZMod p)→ℝ) : √(∑ x,(V u x)^2)≤√t*nrm μ u := by
    change _≤√t*√(ip μ u u)
    rw [←Real.sqrt_mul t0]
    apply Real.sqrt_le_sqrt
    unfold ip FiniteLaw.expect
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    have z := mul_le_mul_of_nonneg_right (ht x) (mul_nonneg (μ.nonneg x) (sq_nonneg (u x)))
    dsimp only [V]
    nlinarith only [z]
  have old := Spectral.bilinear_of_opBound _ (sq_nonneg (p:ℝ)) (Masks.cube_bound hp2 hS) (V f) (V g)
  let u := ∏ e∈S,twist (p:=p) D e
  have u1 : |u|≤1 := by
    dsimp only [u]; rw [Finset.abs_prod]
    exact (prod_le_prod₀ (fun e _=>abs_nonneg _) (fun e _=>twist_abs (p:=p) D e)).trans_eq (by simp)
  have eq : kf μ (fun x y=>∏ e∈S,chiPair D e x y) f g=
      u*(∑ x,∑ y,V f x*Masks.monomial S x y*V g y) := by
    unfold kf
    rw [mul_sum]
    refine sum_congr rfl fun x _=>?_
    rw [mul_sum]
    refine sum_congr rfl fun y _=>?_
    dsimp only
    rw [monomial_eq]
    change _= (∏ e∈S,twist (p:=p) D e)*((μ.weight x*f x)*_* (μ.weight y*g y))
    ring
  rw [eq,abs_mul]
  apply (mul_le_mul_of_nonneg_right u1 (abs_nonneg _)).trans
  rw [one_mul]
  apply old.trans
  calc _ ≤ (p:ℝ)^2*(√t*nrm μ f)*(√t*nrm μ g) := by
              exact mul_le_mul (mul_le_mul_of_nonneg_left (norm f) (sq_nonneg _)) (norm g)
                (Real.sqrt_nonneg _) (mul_nonneg (sq_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Blocks.nrm_nonneg _ _)))
       _ = _ := by calc
                _ = (p:ℝ)^2*(√t)^2*nrm μ f*nrm μ g := by ring
                _ = _ := by rw [Real.sq_sqrt t0]

end Sarkozy.RecordInduction.UpperPrime.JointRows.SignedCube
