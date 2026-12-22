module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The multiplicity-one trace formula of §15. The group average acts on
`Hom(U,V)`; its image is the space of equivariant maps. At multiplicity one,
postcomposition by a commuting operator is scalar on that image. -/

@[expose] public section

namespace Sarkozy.DLK
open Finset LinearMap Representation
open scoped TensorProduct

variable {G U V : Type*} [Group G] [Fintype G]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

omit [Fintype G] in
private theorem trace_postcomp_linHom (σ : Representation ℂ G U) (ρ : Representation ℂ G V)
    (A : V →ₗ[ℂ] V) (g : G) :
    trace ℂ (U →ₗ[ℂ] V) ((llcomp ℂ U V V A) ∘ₗ (linHom σ ρ g)) =
      σ.character g⁻¹ * trace ℂ V (A ∘ₗ ρ g) := by
  let E := dualTensorHomEquiv ℂ U V
  let t := TensorProduct.map (σ.dual g) (A ∘ₗ ρ g)
  have he : (llcomp ℂ U V V A ∘ₗ linHom σ ρ g) ∘ₗ E.toLinearMap = E.toLinearMap ∘ₗ t := by
    apply TensorProduct.ext'
    intro l v
    ext u
    simp [E, t, Module.Dual.transpose_apply]
  have hc : llcomp ℂ U V V A ∘ₗ linHom σ ρ g = E.conj t := by
    ext f u
    obtain ⟨w, rfl⟩ := E.surjective f
    exact congrArg (fun f : U →ₗ[ℂ] V => f u)
      ((DFunLike.congr_fun he w).trans (by simp [LinearEquiv.conj_apply]))
  rw [hc, trace_conj', trace_tensorProduct']
  simp [Representation.character]

/-- Normalized twisted trace on the actual permutation space (or any finite
dimensional representation), weighted by the inverse character. -/
noncomputable def characterTrace (σ : Representation ℂ G U) (ρ : Representation ℂ G V)
    (A : V →ₗ[ℂ] V) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ g : G, σ.character g⁻¹ * trace ℂ V (A ∘ₗ ρ g)

/-- For a constituent of multiplicity one, the average character trace is the
scalar by which a commuting endomorphism acts on every copy of the constituent. -/
theorem multiplicityOne_trace_scalar (σ : Representation ℂ G U) (ρ : Representation ℂ G V)
    (A : IntertwiningMap ρ ρ) (hm : Module.finrank ℂ (IntertwiningMap σ ρ) = 1)
    (f : IntertwiningMap σ ρ) (x : U) :
    A (f x) = characterTrace σ ρ A.toLinearMap • f x := by
  classical
  have hpos : 0 < Module.finrank ℂ (IntertwiningMap σ ρ) := hm.symm ▸ Nat.one_pos
  let : Nontrivial (IntertwiningMap σ ρ) := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨f₀, hf₀⟩ := exists_ne (0 : IntertwiningMap σ ρ)
    (α := IntertwiningMap σ ρ)
  have hspan := (finrank_eq_one_iff_of_nonzero' f₀ hf₀).mp hm
  obtain ⟨z, hz⟩ := hspan (A.comp f₀)
  have hs (u : IntertwiningMap σ ρ) : A.comp u = z • u := by
    obtain ⟨c, hc⟩ := hspan u
    rw [← hc]
    ext v
    change A (c • f₀ v) = z • c • f₀ v
    rw [map_smul, smul_comm, show A (f₀ v) = z • f₀ v from (DFunLike.congr_fun hz.symm v)]
  let τ := linHom σ ρ
  let P := τ.averageMap
  let B : Module.End ℂ (U →ₗ[ℂ] V) := llcomp ℂ U V V A.toLinearMap
  have hBP : B ∘ₗ P = z • P := by
    apply LinearMap.ext
    intro u
    let w := invariantsEquivIntertwiningMap σ ρ ⟨P u, τ.averageMap_invariant u⟩
    exact congrArg IntertwiningMap.toLinearMap (hs w)
  have hdim : Module.finrank ℂ τ.invariants = 1 :=
    (invariantsEquivIntertwiningMap σ ρ).finrank_eq.trans hm
  have htr : trace ℂ _ P = 1 := by
    rw [show P = τ.averageMap from rfl, τ.isProj_averageMap.trace, hdim, Nat.cast_one]
  have hchar : trace ℂ _ (B ∘ₗ P) = characterTrace σ ρ A.toLinearMap := by
    have hp : P = (Fintype.card G : ℂ)⁻¹ • ∑ g : G, τ g := by
      simp [P, averageMap, GroupAlgebra.average, _root_.map_sum]
    rw [hp, comp_smul, ← Module.End.mul_eq_comp, Finset.mul_sum, map_smul, _root_.map_sum]
    unfold characterTrace
    rw [smul_eq_mul]
    congr 1
    exact sum_congr rfl fun g _ => trace_postcomp_linHom σ ρ A.toLinearMap g
  rw [hBP, map_smul, htr, smul_eq_mul, mul_one] at hchar
  rw [← hchar]
  exact DFunLike.congr_fun (hs f) x

end Sarkozy.DLK
