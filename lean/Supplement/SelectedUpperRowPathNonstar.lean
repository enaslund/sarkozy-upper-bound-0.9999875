module

public import Supplement.SelectedUpperRowPathReference
public import Supplement.SelectedMiddleRootTiltNonstar
public import Supplement.SelectedUpperRowPathCompatibility

/-! All 22 folded and the single matching nonstar on the two pinned
triples. Each mask is a six-cycle mask with an explicit two-edge
extraction. Changing Paley orientations multiplies its whole form by
a scalar of absolute value at most one. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.Path
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.Labellings Sarkozy.Peyre
open Sarkozy.ExtractionK Sarkozy.Influence Sarkozy.PositiveRoots
open Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles Sarkozy.Extraction
variable {p : ℕ} [Fact p.Prime]

theorem atom_bound (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b x : Y p) :
    (ref hp h3 W b).weight x≤130/(p:ℝ)^3 := by
  let P := prob (iid hp h3 W b) (fun z=>z∈support b)
  have pp : (10:ℝ)^14≤p := by exact_mod_cast hp
  have p0 : (0:ℝ)<p := by linarith
  have q0 : 0<P := reference_pos hp h3 W b
  have q := reference_mass hp h3 W b
  change 1-15/(p:ℝ)≤P at q
  have hq : 125/130≤P := by
    have z : 15/(p:ℝ)≤5/130 := (div_le_iff₀ p0).mpr (by linarith)
    linarith
  rw [reference_cond]
  change ind (fun z=>z∈support b) x*(iid hp h3 W b).weight x/P≤_
  rw [div_le_iff₀ q0]
  have bound : (iid hp h3 W b).weight x ≤ (5/(p:ℝ))^3 := by
    change (∏ i,(coord hp h3 W b i).weight (x i))≤_
    exact (prod_le_prod₀ (fun i _=>(coord hp h3 W b i).nonneg _) (fun i _=>coord_cap hp h3 W b i (x i))).trans_eq (by simp [div_pow])
  have small := mul_le_mul_of_nonneg_left hq (show 0≤130/(p:ℝ)^3 by positivity)
  by_cases hx : x∈support b
  · simp only [ind,hx,ite_true,one_mul]
    exact bound.trans ((by ring : (5/(p:ℝ))^3=130/(p:ℝ)^3*(125/130)).le.trans small)
  · simp only [ind,hx,ite_false,zero_mul]
    positivity

private theorem cube_masks : ∀ s : Bool,nonstars (Coll.pairSet (sign s)) ⊆ Layer.masks51 := by decide +kernel
private theorem how_many : ∀ s : Bool,(nonstars (Coll.pairSet (sign s))).card≤22 := by decide +kernel

private noncomputable def twist (s : Bool) (e : Fin 3×Fin 3) : ℝ :=
  chiR ((sign s e.1 e.2:ℤ):ZMod p)*chiR (Masks.sign (p:=p) e.1 e.2)

private theorem twist_abs (s : Bool) (e : Fin 3×Fin 3) : |twist (p:=p) s e|≤1 := by
  rw [twist,abs_mul]
  exact (mul_le_mul (by simpa [one_mul] using Extraction.chiR_sign_mul_abs_le (1:ZMod p) ((sign s e.1 e.2:ℤ):ZMod p))
    (by simpa [one_mul] using Extraction.chiR_sign_mul_abs_le (1:ZMod p) (Masks.sign (p:=p) e.1 e.2)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

private theorem monomial_eq (s : Bool) (S : Finset (Fin 3×Fin 3)) (x y : Y p) :
    (∏ e∈S,chiPair (sign s) e x y)=(∏ e∈S,twist (p:=p) s e)*Masks.monomial S x y := by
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

private theorem mask_form (μ : FiniteLaw (Y p)) {t : ℝ} (t0 : 0≤t) (ht : ∀ x,μ.weight x≤t)
    (hp2 : p≠2) (s : Bool) (S : Finset (Fin 3×Fin 3)) (hS : S∈nonstars (Coll.pairSet (sign s))) :
    FormBound μ (fun x y=>∏ e∈S,chiPair (sign s) e x y) ((p:ℝ)^2*t) := by
  intro f g
  let V (u : Y p→ℝ) (x) := μ.weight x*u x
  have norm (u : Y p→ℝ) : √(∑ x,(V u x)^2)≤√t*nrm μ u := by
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
  have old := Spectral.bilinear_of_opBound _ (sq_nonneg (p:ℝ)) (Masks.cube_bound hp2 (cube_masks s hS)) (V f) (V g)
  let u := ∏ e∈S,twist (p:=p) s e
  have u1 : |u|≤1 := by
    dsimp only [u]; rw [Finset.abs_prod]
    exact (prod_le_prod₀ (fun e _=>abs_nonneg _) (fun e _=>twist_abs (p:=p) s e)).trans_eq (by simp)
  have eq : kf μ (fun x y=>∏ e∈S,chiPair (sign s) e x y) f g=
      u*(∑ x,∑ y,V f x*Masks.monomial S x y*V g y) := by
    unfold kf
    rw [mul_sum]
    refine sum_congr rfl fun x _=>?_
    rw [mul_sum]
    refine sum_congr rfl fun y _=>?_
    dsimp only
    rw [monomial_eq]
    change _= (∏ e∈S,twist (p:=p) s e)*((μ.weight x*f x)*_* (μ.weight y*g y))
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

theorem nonstar (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p) (s : Bool) :
    FormBound (ref hp h3 W b) (Coll.nsKer (sign s)) (4200/(p:ℝ)) := by
  let μ := ref hp h3 W b
  have sum := formBound_sum (nonstars (Coll.pairSet (sign s)))
    (μ:=μ) (K:=fun S x y=>∏ e∈S,chiPair (sign s) e x y) (e:=fun _=>(p:ℝ)^2*(130/(p:ℝ)^3))
    (fun S hS=>mask_form μ (by positivity) (atom_bound hp h3 W b) (by omega) s S hS)
  apply FormBound.mono sum
  rw [sum_const,nsmul_eq_mul]
  have count : ((nonstars (Coll.pairSet (sign s))).card:ℝ)≤22 := by exact_mod_cast how_many s
  have p0 : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  field_simp
  linarith only [count]

end Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.Path
