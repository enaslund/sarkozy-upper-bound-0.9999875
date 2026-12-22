module

public import Sarkozy.F7Repair.Law
public import Supplement.FoldTranslationInvariant

/-! Translation averaging splits the actual F21 quadratic form orthogonally.
The form and its diagonal law use the same physical triples as the
decomposition of the reference fold. -/

@[expose] public section

namespace Sarkozy.RecordInduction.VerifiedFold

open Finset Matrix Sarkozy.SignedComponents Sarkozy.PrimeGram Sarkozy.Labellings
  Sarkozy.PartV Sarkozy.BlockInputs Sarkozy.Cuts Sarkozy.Recentering

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

local notation "qF" => (Fintype.card F : ℝ)

/-- The mean on the simultaneous translates of an ordered triple. -/
noncomputable def orbitMean (f : (Fin 3 → F) → ℝ) : (Fin 3 → F) → ℝ :=
  qF⁻¹ • ∑ t : F, (f ∘ trans t)

omit [DecidableEq F] in
theorem orbitMean_apply (f : (Fin 3 → F) → ℝ) (x : Fin 3 → F) :
    orbitMean f x = qF⁻¹ * ∑ t : F, f (trans t x) := by
  simp only [orbitMean, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Function.comp_apply]

omit [DecidableEq F] in
theorem orbitMean_invariant (f : (Fin 3 → F) → ℝ) : ShiftInvariant (orbitMean f) := by
  intro t x
  rw [orbitMean_apply, orbitMean_apply]
  congr 1
  refine Fintype.sum_equiv (Equiv.addLeft t) _ _ fun u => ?_
  congr 1
  funext i
  change (x i + t) + u = x i + (t + u)
  ring

omit [DecidableEq F] in
private theorem orbit_sectors (B : ((Fin 3 → F) → ℝ) →ₗ[ℝ] ((Fin 3 → F) → ℝ) →ₗ[ℝ] ℝ)
    (hB : ∀ (t : F) f g, B (f ∘ trans t) (g ∘ trans t) = B f g)
    (hinv : ∀ f, ShiftInvariant f → 0 ≤ B f f)
    (hperp : ∀ f, orbitMean f = 0 → 0 ≤ B f f) (f : (Fin 3 → F) → ℝ) :
    0 ≤ B f f := by
  let g := orbitMean f
  let r := f - g
  have hq : qF ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hi := orbitMean_invariant f
  have hg (t : F) : g ∘ trans t = g := funext (hi t)
  have hzero : orbitMean r = 0 := by
    funext x
    rw [orbitMean_apply]
    simp only [r, Pi.sub_apply, show ∀ t, g (trans t x) = g x from fun t => hi t x,
      sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, Pi.zero_apply]
    change _ * (_ - qF * orbitMean f x) = 0
    rw [orbitMean_apply, ← mul_assoc, mul_inv_cancel₀ hq, one_mul, sub_self, mul_zero]
  have hL : B g g = B g f := by
    change B g (qF⁻¹ • ∑ t : F, f ∘ trans t) = _
    rw [map_smul, map_sum]
    have he (t : F) : B g (f ∘ trans t) = B g f := by simpa only [hg t] using hB t g f
    simp only [he, sum_const, card_univ, nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hq, one_mul]
  have hR : B g g = B f g := by
    change B (qF⁻¹ • ∑ t : F, f ∘ trans t) g = _
    rw [map_smul, map_sum]
    have he (t : F) : B (f ∘ trans t) g = B f g := by simpa only [hg t] using hB t f g
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, he, sum_const, card_univ,
      nsmul_eq_mul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]
  have hr := hperp r hzero
  change 0 ≤ B (f-g) (f-g) at hr
  simp only [map_sub, LinearMap.sub_apply] at hr
  linarith [hinv g hi]

noncomputable def jointForm (hne : (injLabellings F (foldGraph (Fin 2))).Nonempty) :=
  F7Repair.pairForm (K0 hne) (fun y => lay y 0) (fun y => lay y 1)

theorem jointForm_eq (hne : (injLabellings F (foldGraph (Fin 2))).Nonempty)
    (f g : (Fin 3 → F) → ℝ) :
    jointForm hne f g = f ⬝ᵥ (C0 hne *ᵥ g) := by
  change (∑ y, (K0 hne).weight y * (f (lay y 0) * g (lay y 1))) = _
  rw [← (pairEquiv (F := F)).sum_comp, Fintype.sum_prod_type]
  simp only [dotProduct, mulVec, mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  change (K0 hne).weight (toY (x,y)) * (f (lay (toY (x,y)) 0) * g (lay (toY (x,y)) 1)) =
    f x * ((K0 hne).weight (toY (x,y)) * g y)
  rw [lay_toY_zero, lay_toY_one]; ring

private theorem jointForm_translate (hne : (injLabellings F (foldGraph (Fin 2))).Nonempty)
    (t : F) (f g : (Fin 3 → F) → ℝ) :
    jointForm hne (f ∘ trans t) (g ∘ trans t) = jointForm hne f g := by
  unfold jointForm F7Repair.pairForm
  refine Fintype.sum_equiv (trans t) _ _ fun y => ?_
  have hw : (K0 hne).weight (trans t y) = (K0 hne).weight y :=
    graphLaw_weight_translate _ hne t y
  change _ = (K0 hne).weight (trans t y) * _
  rw [hw]
  rfl

private theorem diag_translate (hne : (injLabellings F (foldGraph (Fin 2))).Nonempty)
    (t : F) (f g : (Fin 3 → F) → ℝ) :
    F7Repair.pairForm (m0 hne) id id (f ∘ trans t) (g ∘ trans t) =
      F7Repair.pairForm (m0 hne) id id f g := by
  refine Fintype.sum_equiv (trans t) _ _ fun x => ?_
  rw [show (m0 hne).weight (trans t x) = (m0 hne).weight x from m0_translate hne t x]
  rfl

theorem physical_sectors (hne : (injLabellings F (foldGraph (Fin 2))).Nonempty) (c : ℝ)
    (hinv : ∀ f, ShiftInvariant f → -c * nrm (m0 hne) f ^ 2 ≤ jointForm hne f f)
    (hperp : ∀ f, orbitMean f = 0 → -c * nrm (m0 hne) f ^ 2 ≤ jointForm hne f f)
    (f : (Fin 3 → F) → ℝ) : -c * nrm (m0 hne) f ^ 2 ≤ jointForm hne f f := by
  let B := jointForm hne + c • F7Repair.pairForm (m0 hne) id id
  have ht (t : F) u v : B (u ∘ trans t) (v ∘ trans t) = B u v := by
    simp only [B, LinearMap.add_apply, LinearMap.smul_apply, jointForm_translate, diag_translate]
  have he (u : (Fin 3 → F) → ℝ) : B u u = jointForm hne u u + c * nrm (m0 hne) u ^ 2 := by
    simp only [B, LinearMap.add_apply, LinearMap.smul_apply, nrm_sq_eq]
    rfl
  have h := orbit_sectors B ht (fun u hu => by rw [he]; linarith [hinv u hu])
    (fun u hu => by rw [he]; linarith [hperp u hu]) f
  rw [he] at h; linarith

end Sarkozy.RecordInduction.VerifiedFold
