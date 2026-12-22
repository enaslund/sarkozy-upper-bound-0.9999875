module

public import Supplement.PrincipalSeriesRows
public import Mathlib.LinearAlgebra.Basis.Fin

/-! The determinant square class on the projective group and its restriction
to the split and nonsplit tori. -/

@[expose] public section

namespace Sarkozy.DLK.Steinberg
open Sarkozy.Characters Sarkozy.Target Finset Principal
open scoped Classical

variable {p : ℕ} [hp : Fact p.Prime]
local notation "Γ" => ProjectiveGroup p
local notation "K" => GaloisField p 2
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
noncomputable local instance : Fintype K := Fintype.ofFinite _
attribute [local instance] torusFintype

theorem chi_multiplier_lift {g : Γ} {A : PlaneAut p} (h : projectiveLinearAction p A = g.val)
    (x : Option (ZMod p)) : chiC p (multiplier g x : ZMod p) = chiC p (wedgeDet A) := by
  have hc : chiC p ((lineScale A x : ZMod p)^2) = 1 := by
    change ((quadraticChar _ _ : ℤ) : ℂ) = 1
    rw [quadraticChar_sq_one' (lineScale A x).ne_zero, Int.cast_one]
  have he : factor A x * lineScale A x ^ 2 = detUnit A := by simp [factor]
  have hf := congrArg (fun u : (ZMod p)ˣ => chiC p (u : ZMod p)) he
  rw [multiplier_lift h]
  simpa only [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, hc, mul_one, detUnit, Units.val_mk0] using hf

theorem chi_multiplier_eq (g : Γ) (x y : Option (ZMod p)) :
    chiC p (multiplier g x : ZMod p) = chiC p (multiplier g y : ZMod p) :=
  (chi_multiplier_lift g.property.choose_spec x).trans (chi_multiplier_lift g.property.choose_spec y).symm

noncomputable def signCharacter (p : ℕ) [Fact p.Prime] : ProjectiveGroup p →* ℂ where
  toFun g := chiC p (multiplier g none : ZMod p)
  map_one' := by simp [multiplier_one]
  map_mul' g h := by rw [multiplier_mul, Units.val_mul, map_mul, chi_multiplier_eq g _ none]

theorem sign_split (a : (ZMod p)ˣ) : signCharacter p (splitDilation p a) = chiC p (a : ZMod p) := by
  change chiC p (multiplier (splitDilation p a) none : ZMod p) = _
  rw [chi_multiplier_eq _ none (some 0), dilation_weight_zero]

theorem wedgeDet_eq_det (A : PlaneAut p) : wedgeDet A = A.toLinearMap.det := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd (ZMod p)), Matrix.det_fin_two]
  simp [wedgeDet, wedge, LinearMap.toMatrix_apply, mul_comm]

theorem det_quadratic (α : K) (ha : FiniteField.frobeniusAlgHom (ZMod p) K α ≠ α)
    (ξ : Kˣ) : wedgeDet (quadraticMultiplication (quadratic_rank p) α ha ξ) = Algebra.norm (ZMod p) (ξ : K) := by
  rw [wedgeDet_eq_det, Algebra.norm_apply]
  exact LinearMap.det_conj _ (quadraticCoordEquiv (quadratic_rank p) α ha).symm

theorem sign_nonsplit (hp2 : p ≠ 2) (α : K) (ha : FiniteField.frobeniusAlgHom (ZMod p) K α ≠ α)
    (s : NormOneTorus (ZMod p) K) :
    signCharacter p (nonsplitClass α ha s) = (normOneParity hp2 s : ℂ) := by
  obtain ⟨ξ, rfl⟩ := frobeniusRatio_surjective (quadratic_rank p) s
  change chiC p (multiplier (nonsplitClass α ha (frobeniusRatio (quadratic_rank p) ξ)) none : ZMod p) = _
  rw [chi_multiplier_lift (quadraticMultiplication_projective (quadratic_rank p) α ha ξ),
    det_quadratic]
  let n := Algebra.norm (ZMod p) (ξ : K)
  have hn : n ≠ 0 := (Algebra.norm_ne_zero_iff).mpr ξ.ne_zero
  have horig := quadraticChar_eq_pow_of_char_ne_two' (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n]) n
  have he := congrArg (algebraMap (ZMod p) K) horig
  have hnmap : algebraMap (ZMod p) K n = (ξ : K) ^ (p+1) := by
    rw [show n = Algebra.norm (ZMod p) (ξ : K) from rfl, FiniteField.algebraMap_norm_eq_prod_pow,
      quadratic_rank, Finset.prod_range_succ, Finset.prod_range_succ]
    simp [Nat.card_eq_fintype_card, ZMod.card, pow_succ, mul_comm]
  rw [map_intCast, map_pow, ZMod.card, hnmap, ← pow_mul] at he
  have hratio : ((frobeniusRatio (quadratic_rank p) ξ).val : K) = (ξ : K) ^ (p-1) := by
    change (↑(ξ ^ (Fintype.card (ZMod p) - 1)) : K) = _
    rw [ZMod.card, Units.val_pow_eq_pow_val]
  obtain ⟨k, hk⟩ := hp.out.odd_of_ne_two hp2
  have exps : (p+1)*(p/2) = (p-1)*((p+1)/2) := by
    have h₁ : p / 2 = k := by omega
    have h₂ : (p+1)/2 = k+1 := by omega
    have h₃ : p-1 = 2*k := by omega
    rw [h₁, h₂, h₃, hk]; ring
  rw [exps, pow_mul, ← hratio] at he
  let : Fact (2 < p) := ⟨lt_of_le_of_ne hp.out.two_le hp2.symm⟩
  have hminus := CharP.neg_one_ne_one K p
  change ((quadraticChar (ZMod p) n : ℤ) : ℂ) =
    ((if _ = (1 : K) then (1 : ℂˣ) else -1) : ℂˣ)
  rcases quadraticChar_dichotomy hn with h | h <;> rw [h] at he ⊢ <;> norm_num at he
  · simp [← he]
  · simp [← he, hminus]

end Sarkozy.DLK.Steinberg
