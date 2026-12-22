module

public import Supplement.PhysicalUpperStrictOld
public import Supplement.SelectedCountingForm
public import Supplement.SelectedMiddleRootTiltTriangleLeading

/-! The 51 nonstar monomials in the strict SS comparison act only on one
source triple and one target triple. Summing out the other six positions
on each injective half preserves the uniform law on injective triples. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Strict

open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.Labellings
open Sarkozy.Influence (OpBound chiR chiR_mul chiR_sign)
open Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles

variable {p : ℕ} [Fact p.Prime]

def readActive {F : Type} (i : Fin 3) (x : Half F) : Fin 3 → F := active i x

private theorem triple_weight {F : Type} [Fintype F] [DecidableEq F] [Nonempty (Half F)]
    (i : Fin 3) (z : Fin 3 → F) :
    ((FiniteLaw.uniform (Half F)).map (readActive i)).weight z ≤ (Fintype.card (Fin 3 ↪ F):ℝ)⁻¹ := by
  classical
  let C := (Fintype.card F - 3).descFactorial 6
  have hcard : Fintype.card (Half F)=Fintype.card (Fin 3 ↪ F)*C := by
    simpa [C] using
      count_completions (F:=F) i (univ : Finset (Fin 3 ↪ F))
  have hH : (0:ℝ)<Fintype.card (Half F) := Nat.cast_pos.mpr Fintype.card_pos
  have hC : (0:ℝ)<C := by
    exact_mod_cast (Nat.pos_of_mul_pos_left (hcard ▸ (Fintype.card_pos : 0<Fintype.card (Half F))))
  have hT : (0:ℝ)<Fintype.card (Fin 3 ↪ F) := by
    exact_mod_cast (Nat.pos_of_mul_pos_right (hcard ▸ (Fintype.card_pos : 0<Fintype.card (Half F))))
  change (∑ x : Half F, if readActive i x=z then (Fintype.card (Half F):ℝ)⁻¹ else 0) ≤ _
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  by_cases hz : Function.Injective z
  · let t : Fin 3 ↪ F := ⟨z,hz⟩
    have eq : (univ.filter (fun x : Half F => readActive i x=z))=univ.filter (fun x => active i x ∈ ({t}:Finset _)) := by
      ext x; simp [readActive,t,Function.Embedding.ext_iff,funext_iff]
    rw [eq,count_completions,card_singleton,one_mul]
    change (C:ℝ)*(Fintype.card (Half F):ℝ)⁻¹ ≤ _
    rw [hcard,Nat.cast_mul,mul_inv_rev]
    field_simp
    exact le_rfl
  · have empty : (univ.filter (fun x : Half F => readActive i x=z))=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have h := (mem_filter.mp hx).2
      exact hz (h ▸ (active i x).injective)
    rw [empty,card_empty,Nat.cast_zero,zero_mul]
    positivity

private theorem physical_weight [Nonempty (Half (ZMod p))] (hp : 9 ≤ p) (i : Fin 3)
    (z : Fin 3 → ZMod p) : ((FiniteLaw.uniform (Half (ZMod p))).map (readActive i)).weight z ≤ 2/(p:ℝ)^3 := by
  apply (triple_weight i z).trans
  rw [Fintype.card_embedding_eq,Fintype.card_fin,ZMod.card]
  have card : (p.descFactorial 3:ℝ)=(p:ℝ)*(p-1)*(p-2) := by
    simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,mul_one,Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_sub (by omega : 2 ≤ p),Nat.cast_ofNat,Nat.cast_one]
    ring
  rw [card,←one_div]
  have h : (9:ℝ)≤p := by exact_mod_cast hp
  have h₁ : 0<(p:ℝ) := by linarith
  have h₂ : 0 < (p:ℝ)-2 := by linarith
  have h₃ : 0 < (p:ℝ)-1 := by linarith
  rw [div_le_div_iff₀ (mul_pos (mul_pos h₁ h₃) h₂) (by positivity)]
  nlinarith [mul_nonneg (show 0≤(p:ℝ)-9 by linarith) (sq_nonneg (p:ℝ)),
    mul_nonneg (show 0≤(p:ℝ)-6 by linarith) (sq_nonneg (p:ℝ))]

/-- An unsigned SS monomial uses exactly the oriented triangle's edge mask.
Changing the signs of the six possible characters multiplies its counting
kernel by a constant of absolute value one. -/
noncomputable def ssTerm (M : Masks.Mask) (x y : Fin 3 → ZMod p) : ℝ :=
  ∏ e ∈ M, chiR (y e.2-x e.1)

private theorem unsigned_bound (hp : p≠2) {M : Masks.Mask} (hM : M∈Layer.masks51) :
    OpBound univ univ (ssTerm (p:=p) M) ((p:ℝ)^2) := by
  let a (e : Fin 3 × Fin 3) := chiR (Masks.sign (p:=p) e.1 e.2)
  have abs_a (e) : |a e|=1 := by
    have h : Masks.sign (p:=p) e.1 e.2=1 ∨ Masks.sign (p:=p) e.1 e.2= -1 := by unfold Masks.sign; split <;> simp
    rcases chiR_sign h with h|h <;> simp [a,h]
  let t := ∏ e∈M,a e
  have habs : |t|=1 := by simp [t,abs_prod,abs_a]
  have h := (Masks.cube_bound (p:=p) hp hM).smul t
  refine Extraction.OpBound.congr' h (fun x y => ?_) (by rw [habs,one_mul])
  rw [Masks.monomial_eq]
  unfold Masks.term ssTerm
  simp only [chiR_mul,prod_mul_distrib]
  change t*(t*_)=_
  rw [←mul_assoc,←sq,←sq_abs,habs,one_pow,one_mul]

/-- On the uniform injective nine-label halves the sum of all the SS
nonstars, with their original positive signs, has norm at most 102/p. -/
theorem physical_nonstars [Nonempty (Half (ZMod p))] (hp : 9 ≤ p) (src dst : Fin 3)
    (f g : Half (ZMod p) → ℝ) :
    let μ := FiniteLaw.uniform (Half (ZMod p))
    |kernelForm μ μ (fun x y => ∑ M ∈ Layer.masks51,ssTerm M (readActive src x) (readActive dst y)) f g|
      ≤ (102/(p:ℝ))*nrm μ f*nrm μ g := by
  intro μ
  let K (M : Masks.Mask) (x y : Half (ZMod p)) := ssTerm M (readActive src x) (readActive dst y)
  have each (M) (hM : M∈Layer.masks51) : |kernelForm μ μ (K M) f g| ≤ (2/(p:ℝ))*nrm μ f*nrm μ g := by
    apply (projection_norm_iff μ (readActive src) (readActive dst) (ssTerm M) _).1 _ f g
    intro F G
    have h := kernelForm_of_counting_norm _ _ _ (by positivity : (0:ℝ)≤2/(p:ℝ)^3) (sq_nonneg _)
      (physical_weight hp src) (physical_weight hp dst) (unsigned_bound (by omega) hM) F G
    convert h using 1
    have h₀ : (p:ℝ)≠0 := by exact_mod_cast (by omega : p≠0)
    field_simp
    rfl
  have sum_form (S : Finset Masks.Mask) :
      kernelForm μ μ (fun x y => ∑ M∈S,K M x y) f g = ∑ M∈S,kernelForm μ μ (K M) f g := by
    induction S using Finset.induction_on with
    | empty => simp [kernelForm,LinearMap.mk₂_apply]
    | @insert M S h ih => simp only [sum_insert h]; rw [←ih,Layer.kernelForm_add_kernel]
  change |kernelForm μ μ (fun x y => ∑ M∈Layer.masks51,K M x y) f g| ≤ _
  rw [sum_form]
  apply ((abs_sum_le_sum_abs _ _).trans (sum_le_sum each)).trans_eq
  rw [sum_const,show Layer.masks51.card=51 by decide +kernel,nsmul_eq_mul]
  push_cast
  ring

end Sarkozy.RecordInduction.UpperRepair.Nine.Strict
