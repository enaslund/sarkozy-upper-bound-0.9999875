module

public import Supplement.FourCycleActionOrbit
public import Supplement.FourCycleProjectionData
public import Mathlib.RepresentationTheory.Character

/-! # Frobenius reciprocity for the paper's ordered-pair representation

Evaluation at the base pair identifies intertwiners into functions on pairs
with functionals invariant under its split diagonal stabilizer. Averaging
the character over that stabilizer therefore computes the multiplicity from
the split torus alone.
-/

@[expose] public section

namespace Sarkozy.DLK
open Finset Matrix Representation

set_option autoImplicit false

variable {p : ℕ} [Fact p.Prime]
local notation "Γ" => ProjectiveGroup p
local notation "X" => Target.distinctPairs p
variable {V : Type*} [AddCommGroup V] [Module ℂ V]


theorem pairRep_apply (g : Γ) (f : X → ℂ) (x : X) :
    pairRep p g f x = f (g⁻¹ • x) := by
  change (Equiv.Perm.permMatrix ℂ (projectivePairAction p g).symm *ᵥ f) x = _
  rw [Matrix.permMatrix_mulVec]
  rfl

/-- Torus intertwiners are exactly the scalar functionals fixed by every dilation. -/
abbrev TorusFunctional (ρ : Representation ℂ (ProjectiveGroup p) V) : Type _ :=
  Representation.IntertwiningMap (MonoidHom.comp ρ (splitDilation p))
  (Representation.trivial ℂ (ZMod p)ˣ ℂ)

noncomputable def pairMover (x : X) : Γ :=
  Classical.choose (projectivePairAction_transitive x)

private theorem mover_spec (x : X) : pairMover x • basePair p = x :=
  Classical.choose_spec (projectivePairAction_transitive x)

private theorem functional_stabilizer (σ : Representation ℂ (ProjectiveGroup p) V) (l : TorusFunctional (p := p) (V := V) σ) (g : Γ) (hg : g • basePair p = basePair p)
    (v : V) : l (σ g v) = l v := by
  have he : g ∈ MulAction.stabilizer Γ (basePair p) := hg
  rw [stabilizer_basePair_eq] at he
  obtain ⟨a, rfl⟩ := he
  exact IntertwiningMap.isIntertwining (MonoidHom.comp σ (splitDilation p))
    (Representation.trivial ℂ (ZMod p)ˣ ℂ) l a v

private theorem transport_independent (σ : Representation ℂ (ProjectiveGroup p) V) (l : TorusFunctional (p := p) (V := V) σ) (x : X) (g : Γ) (hg : g • basePair p = x)
    (v : V) : l (σ (pairMover x)⁻¹ v) = l (σ g⁻¹ v) := by
  let k := (pairMover x)⁻¹ * g
  have hk : k • basePair p = basePair p := by
    change ((pairMover x)⁻¹ * g) • _ = _
    rw [mul_smul, hg]
    exact (inv_smul_eq_iff.mpr (mover_spec x).symm)
  have he := functional_stabilizer (p := p) (V := V) σ l k hk (σ g⁻¹ v)
  simpa only [← Module.End.mul_apply, ← map_mul, k, mul_inv_cancel_right] using he

/-- Extend a torus-invariant functional along translations of the base pair. -/
noncomputable def extendPairLinear (σ : Representation ℂ (ProjectiveGroup p) V)
    (l : TorusFunctional (p := p) (V := V) σ) : V →ₗ[ℂ] (X → ℂ) where
  toFun v x := l (σ (pairMover x)⁻¹ v)
  map_add' v w := by ext x; simp
  map_smul' c v := by ext x; simp

noncomputable def extendPairFunctional (σ : Representation ℂ (ProjectiveGroup p) V)
    (l : TorusFunctional (p := p) (V := V) σ) : IntertwiningMap σ (pairRep p) where
  toLinearMap := extendPairLinear σ l
  isIntertwining' g := by
    apply LinearMap.ext
    intro v
    funext x
    change extendPairLinear σ l (σ g v) x = pairRep p g (extendPairLinear σ l v) x
    rw [pairRep_apply]
    change l (σ (pairMover x)⁻¹ (σ g v)) = l (σ (pairMover (g⁻¹ • x))⁻¹ v)
    have h := transport_independent (p := p) (V := V) σ l (g⁻¹ • x) (g⁻¹ * pairMover x)
      (by rw [mul_smul, mover_spec]) v
    simpa only [_root_.mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply] using h.symm

noncomputable def evaluatePairAtBase (σ : Representation ℂ (ProjectiveGroup p) V) (T : IntertwiningMap σ (pairRep p)) :
    TorusFunctional (p := p) (V := V) σ where
  toLinearMap := (LinearMap.proj (R := ℂ) (φ := fun _ : X => ℂ) (basePair p)).comp T.toLinearMap
  isIntertwining' a := by
    apply LinearMap.ext
    intro v
    change T (σ (splitDilation p a) v) (basePair p) = T v (basePair p)
    rw [T.isIntertwining, pairRep_apply]
    apply congrArg (T v)
    have h : splitDilation p a⁻¹ ∈ MulAction.stabilizer Γ (basePair p) := by
      rw [stabilizer_basePair_eq]; exact ⟨a⁻¹, rfl⟩
    simpa only [map_inv] using (show splitDilation p a⁻¹ • basePair p = basePair p from h)

/-- Evaluation at `(0,∞)` gives the Frobenius reciprocity isomorphism. -/
noncomputable def pairFrobenius (σ : Representation ℂ (ProjectiveGroup p) V) :
    IntertwiningMap σ (pairRep p) ≃ₗ[ℂ] TorusFunctional (p := p) (V := V) σ where
  toFun := evaluatePairAtBase (p := p) (V := V) σ
  invFun := extendPairFunctional (p := p) (V := V) σ
  left_inv T := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    funext x
    change T (σ (pairMover x)⁻¹ v) (basePair p) = T v x
    rw [T.isIntertwining, pairRep_apply, inv_inv, mover_spec]
  right_inv l := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    change l (σ (pairMover (basePair p))⁻¹ v) = l v
    simpa only [inv_one, map_one, Module.End.one_apply] using
      transport_independent (p := p) (V := V) σ l (basePair p) 1 (one_smul _ _) v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The dimension of the multiplicity space is the average character of `σ`
on the diagonal subgroup, including the identity. -/
theorem pair_multiplicity_torus_average (σ : Representation ℂ (ProjectiveGroup p) V) [FiniteDimensional ℂ V] :
    (Module.finrank ℂ (IntertwiningMap σ (pairRep p)) : ℂ) =
      ((p-1 : ℕ) : ℂ)⁻¹ * ∑ a : (ZMod p)ˣ, σ.character (splitDilation p a) := by
  rw [(pairFrobenius (p := p) (V := V) σ).finrank_eq]
  have h := card_inv_mul_sum_char_mul_char_eq_finrank (σ.comp (splitDilation p))
    (Representation.trivial ℂ (ZMod p)ˣ ℂ)
  rw [← h, Nat.card_eq_fintype_card, ZMod.card_units]
  congr 1
  calc
    _ = ∑ a : (ZMod p)ˣ, σ.character (splitDilation p a⁻¹) := by
      apply sum_congr rfl
      intro a _
      change LinearMap.trace ℂ ℂ (LinearMap.id) * σ.character (splitDilation p a⁻¹) = _
      simp
    _ = _ := Equiv.sum_comp (Equiv.inv (ZMod p)ˣ) (fun a => σ.character (splitDilation p a))

end Sarkozy.DLK
