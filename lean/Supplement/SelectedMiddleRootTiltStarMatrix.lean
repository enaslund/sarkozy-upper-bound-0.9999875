module

public import Supplement.SelectedMiddleRootTiltTriangleEstimates
public import Sarkozy.SpectralD.StarMatrixNorm

/-! The coefficient matrix for the twelve singleton and star monomials in the
directed triangle, with the paper's exact irrational norm ceiling. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles.Star
open Finset Complex Sarkozy.SpectralC Sarkozy.SpectralD.StarMatrix Sarkozy.PositiveRoots
open scoped ComplexConjugate

def pair (j : Fin 3) : Finset (Fin 3) := {j+1,j+2}
def pairs : Finset (Finset (Fin 3)) := univ.image pair
def pairIdx (j : Fin 3) : ↥pairs := ⟨pair j,mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩
noncomputable def pairEquiv : Fin 3 ≃ ↥pairs := Equiv.ofBijective pairIdx (by decide +kernel)

def signD (i j : Fin 3) : ℤ := if i=j+2 then 1 else if i=j+1 then -1 else 0
def D (i j : Fin 3) : ℝ := signD i j
def L (i : Fin 3) (S : Finset (Fin 3)) : ℝ := if S=pair i then -1 else 0
def R (S : Finset (Fin 3)) (j : Fin 3) := L j S

private theorem geometry : (∀ j : Fin 3, j+1≠j+2 ∧ (pair j).card=2) ∧
    Function.Injective pair := by decide +kernel

private theorem products {α : Type*} [CommMonoid α] (i : Fin 3) (F : Fin 3 → α) :
    ∏ j ∈ pair i, F j = F (i+1)*F (i+2) := prod_pair (geometry.1 i).1

/-- With these signs and supports the star expansion agrees pointwise with
the twelve signed monomials in the physical kernel. -/
theorem physical {p : ℕ} [Fact p.Prime] (x y : Config (ZMod p)) :
    starPart D L R pairs x y = Masks.leading x y := by
  classical
  let c (j i : Fin 3) := chiRe (y j-x i)
  have hs (j : Fin 3) : ∑ i, D i j*c j i = c j (j+2)-c j (j+1) := by
    fin_cases j <;> simp [D,signD,Fin.sum_univ_three] <;> ring
  have hl (i : Fin 3) (F : Finset (Fin 3) → ℝ) :
      ∑ S ∈ pairs, L i S*F S = -F (pair i) := by
    simp [pairs,L,Finset.sum_image geometry.2.injOn,ite_mul,geometry.2.eq_iff]
  unfold starPart Masks.leading
  simp only [R]
  rw [sum_comm (f := fun i j => D i j * chiRe (y j - x i)),
    sum_congr rfl (fun j _ => hs j), sum_congr rfl (fun i _ => hl i _),
    sum_comm (s := pairs), sum_congr rfl (fun j _ => hl j _)]
  simp only [products,←sum_add_distrib]
  apply sum_congr rfl; intro j _
  change c j (j+2)-c j (j+1)+ -(c (j+1) j*c (j+2) j)+ -(c j (j+1)*c j (j+2)) = _
  change _ = c j (j+2)-c j (j+1)-c j (j+2)*c j (j+1)-c (j+1) j*c (j+2) j
  ring

abbrev Index := Feat (Fin 3) pairs
noncomputable def coeff : Index → Index → ℂ := matI (starM0 L R pairs) (starM1 D pairs)

private theorem coords (i j : Fin 3) :
    coeff (.inl i) (.inl j)=I*(D i j : ℂ) ∧
    coeff (.inl i) (.inr (pairEquiv j))=(if j=i then -1 else 0) ∧
    coeff (.inr (pairEquiv i)) (.inl j)=(if j=i then -1 else 0) ∧
    coeff (.inr (pairEquiv i)) (.inr (pairEquiv j))=0 := by
  change _ ∧ coeff (.inl i) (.inr (pairIdx j))=_ ∧ coeff (.inr (pairIdx i)) (.inl j)=_ ∧
    coeff (.inr (pairIdx i)) (.inr (pairIdx j))=_
  by_cases h : i=j <;> simp [coeff,matI,starM0,starM1,R,L,pairIdx,
    (geometry.1 j).2,geometry.2.eq_iff,h,eq_comm]

private def diff (v : Fin 3 → ℂ) (i : Fin 3) := v (i+1)-v (i+2)

private theorem action (z : Index → ℂ) (i : Fin 3) :
    let v := fun j => z (.inl j)
    let y := fun j => z (.inr (pairEquiv j))
    mulV coeff z (.inl i)=I*diff v i-y i ∧ mulV coeff z (.inr (pairEquiv i))= -v i := by
  dsimp only
  simp only [mulV,Fintype.sum_sum_type]
  rw [←Equiv.sum_comp pairEquiv (fun j => coeff (.inl i) (.inr j)*z (.inr j)),
    ←Equiv.sum_comp pairEquiv (fun j => coeff (.inr (pairEquiv i)) (.inr j)*z (.inr j))]
  simp only [(coords _ _).1,(coords _ _).2.1,(coords _ _).2.2.1,(coords _ _).2.2.2,
    ite_mul,neg_one_mul,zero_mul,sum_ite_eq',mem_univ,↓reduceIte,sum_const_zero,add_zero,
    and_true]
  fin_cases i <;> simp [Fin.sum_univ_three,diff,D,signD] <;> ring

private theorem variation (v : Fin 3 → ℂ) :
    ∑ i, ‖diff v i‖^2 + ‖∑ i, v i‖^2 = 3 * ∑ i, ‖v i‖^2 := by
  simp [Fin.sum_univ_three,diff,Complex.sq_norm,Complex.normSq_apply]
  ring

private theorem roots :
    let s := Layer.kappa^2
    1<s ∧ (s-1)^2=3*s := by
  unfold Layer.kappa
  dsimp only
  have h3 := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have h7 := Real.sq_sqrt (by norm_num : (0:ℝ)≤7)
  have hs : 1 < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  have ht : 2 < Real.sqrt 7 := by nlinarith [Real.sqrt_nonneg 7]
  constructor
  · nlinarith [sq_nonneg (Real.sqrt 3+Real.sqrt 7-2)]
  · linear_combination (Real.sqrt 3^2/16+Real.sqrt 3*Real.sqrt 7/4+
        3*Real.sqrt 7^2/8-17/16) * h3 +
        (Real.sqrt 7^2/16+Real.sqrt 3*Real.sqrt 7/4+5/16) * h7

private theorem square (s : ℝ) (v t y : ℂ) :
    (s-1)*(s*(‖v‖^2+‖y‖^2)-(‖I*t-y‖^2+‖v‖^2))
      = ‖((s-1:ℝ):ℂ)*y+I*t‖^2 + ((s-1)^2*‖v‖^2-s*‖t‖^2) := by
  simp [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

private theorem norm_split (z : Index → ℂ) :
    vnorm z^2 = (∑ i : Fin 3, ‖z (.inl i)‖^2) + ∑ i : Fin 3, ‖z (.inr (pairEquiv i))‖^2 := by
  rw [vnorm_sq,Fintype.sum_sum_type,Equiv.sum_comp pairEquiv (fun j => ‖z (.inr j)‖^2)]

/-- The action of the exact six-by-six signed matrix has norm at most
`(sqrt 3 + sqrt 7)/2`. The completed square uses only the triangle's three
coordinate differences and the identity (κ²−1)²=3κ². -/
theorem coefficient_norm : NormLe coeff Layer.kappa := by
  intro w z
  let v (i : Fin 3) := z (.inl i)
  let y (i : Fin 3) := z (.inr (pairEquiv i))
  let s := Layer.kappa^2
  have hr : 1<s ∧ (s-1)^2=3*s := roots
  have hsplit := norm_split z
  have him : vnorm (mulV coeff z)^2 =
      (∑ i, ‖I*diff v i-y i‖^2)+∑ i, ‖v i‖^2 := by
    rw [norm_split]
    simp only [(action _ _).1,(action _ _).2,norm_neg]; rfl
  have energy : (s-1)*(s*(vnorm z)^2-vnorm (mulV coeff z)^2) =
      (∑ i, ‖((s-1:ℝ):ℂ)*y i+I*diff v i‖^2)+s*‖∑ i, v i‖^2 := by
    rw [hsplit,him]
    change (s-1)*(s*((∑ i, ‖v i‖^2)+∑ i, ‖y i‖^2)-((∑ i, ‖I*diff v i-y i‖^2)+∑ i, ‖v i‖^2))=_
    have h := sum_congr (s₁ := (univ : Finset (Fin 3))) rfl (fun i _ => square s (v i) (diff v i) (y i))
    simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,hr.2] at h
    linarith only [h,congrArg (s*·) (variation v)]
  have hz : vnorm (mulV coeff z) ≤ Layer.kappa*vnorm z := by
    have hp : 0≤(∑ i, ‖((s-1:ℝ):ℂ)*y i+I*diff v i‖^2)+s*‖∑ i,v i‖^2 := by
      dsimp only [s]; positivity
    have hsq := nonneg_of_mul_nonneg_right (hp.trans_eq energy.symm) (sub_pos.mpr hr.1)
    have hk : 0≤Layer.kappa := by unfold Layer.kappa; positivity
    exact le_of_sq_le_sq (by dsimp only [s] at hsq; nlinarith only [hsq])
      (mul_nonneg hk (vnorm_nonneg z))
  rw [bform_mulV]
  calc _ ≤ ∑ i, ‖w i‖*‖mulV coeff z i‖ := (norm_sum_le _ _).trans_eq (by simp)
       _ ≤ vnorm w * vnorm (mulV coeff z) := Real.sum_mul_le_sqrt_mul_sqrt univ _ _
       _ ≤ _ := (mul_le_mul_of_nonneg_left hz (vnorm_nonneg _)).trans_eq (by ring)

end Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles.Star
