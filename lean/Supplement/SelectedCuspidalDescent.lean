module

public import Supplement.PairTableSpanning

/-! Descent of the cuspidal row of the ordinary GL₂ character table
(Appendix A, Fulton–Harris §5.2) to the projective group used in §15. -/
@[expose] public section

namespace Sarkozy.DLK
open Finset

/-- A representation of a finite group descends along a surjection if
its character on every kernel element is its degree. The trace of
the kernel averaging projection gives an invariant space of full rank. -/
theorem descend_of_kernel_character {G H V : Type} [Group G] [Finite G] [Group H]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : G →* H) (onto : Function.Surjective f) (ρ : Representation ℂ G V)
    (h : ∀ x ∈ f.ker, ρ.character x = Module.finrank ℂ V) :
    ∃ σ : Representation ℂ H V, ∀ x, σ (f x) = ρ x := by
  classical
  let : Fintype f.ker := Fintype.ofFinite _
  let R : Representation ℂ f.ker V := ρ.comp f.ker.subtype
  have hk (x : f.ker) : R.character x = Module.finrank ℂ V := h x x.property
  let : Invertible (Nat.card f.ker : ℂ) := invertibleOfNonzero (by exact_mod_cast Nat.card_pos.ne')
  have hd := R.card_inv_mul_sum_char_eq_finrank
  simp only [hk,sum_const,card_univ,nsmul_eq_mul,Fintype.card_eq_nat_card] at hd
  have hNZ : (Nat.card f.ker : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [← mul_assoc,inv_mul_cancel₀ hNZ,one_mul] at hd
  have hf : R.invariants = ⊤ := Submodule.eq_top_of_finrank_eq (by exact_mod_cast hd.symm)
  have ker : f.ker ≤ ρ.asGroupHom.ker := by
    intro x hx
    apply Units.ext
    apply LinearMap.ext
    intro v
    have hv : v ∈ R.invariants := by rw [hf]; trivial
    exact (R.mem_invariants v).mp hv ⟨x,hx⟩
  let T := f.liftOfSurjective onto ⟨ρ.asGroupHom,ker⟩
  refine ⟨(Units.coeHom (Module.End ℂ V)).comp T,?_⟩
  intro x
  change ↑(T (f x)) = ρ x
  rw [show T (f x) = ρ.asGroupHom x from f.liftOfRightInverse_comp_apply _ _ _ x]
  exact ρ.asGroupHom_apply x

variable {p : ℕ} [Fact p.Prime]
noncomputable local instance (q : ℕ) [Fact q.Prime] : Fintype (GaloisField q 2) := Fintype.ofFinite _

local notation "K" => GaloisField p 2
local notation "U" => NormOneTorus (ZMod p) K
local notation "ratio" => frobeniusRatio (quadratic_rank p)

/-- Frobenius acts by inversion on the norm-one group. -/
theorem torus_frobenius (s : U) : s ^ p = s⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ]
  apply Subtype.ext
  simpa [ZMod.card] using ((mem_rootsOfUnity _ _).mp s.property)

noncomputable def OrdinaryCuspidalTable : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
  ∀ φ : (GaloisField p 2)ˣ →* ℂˣ, (∃ z, φ (z ^ p) ≠ φ z) →
  ∃ ρ : Representation ℂ (PlaneAut p) (Fin (p-1) → ℂ),
    (∀ (B : PlaneAut p) (u : (ZMod p)ˣ), (∀ v, B v = (u : ZMod p) • v) →
      ρ.character B = ((p-1 : ℕ) : ℂ) * φ (Units.map (algebraMap (ZMod p) (GaloisField p 2)).toMonoidHom u)) ∧
    ρ.character (Principal.translationLift p)⁻¹ = -1 ∧
    (∀ a : (ZMod p)ˣ, a ≠ 1 → ρ.character (Principal.dilationLift a)⁻¹ = 0) ∧
    (∀ (α : GaloisField p 2) (ha : FiniteField.frobeniusAlgHom (ZMod p) _ α ≠ α)
      (z : (GaloisField p 2)ˣ), frobeniusRatio (quadratic_rank p) z ≠ 1 →
      ρ.character (quadraticMultiplication (quadratic_rank p) α ha z)⁻¹ =
        -((φ z⁻¹ : ℂ) + (φ ((z⁻¹)^p) : ℂ)))

private theorem cuspidalRow (table : OrdinaryCuspidalTable) (hp2 : p ≠ 2)
    (ν : U →* ℂˣ) (hv : ν ^ 2 ≠ 1) :
    ∃ σ : Representation ℂ (ProjectiveGroup p) (Fin (p-1) → ℂ), SeriesRows (.cuspidal ν hv)
      hp2 (quadraticBasisElement p).val (quadraticBasisElement p).property σ := by
  classical
  let f := (projectiveLinearAction p).rangeRestrict
  let α := (quadraticBasisElement p).val
  have hα : FiniteField.frobeniusAlgHom (ZMod p) K α ≠ α := (quadraticBasisElement p).property
  let φ := ν.comp ratio
  have regular : ∃ z, φ (z ^ p) ≠ φ z := by
    by_contra! contra
    apply hv
    apply MonoidHom.ext
    intro s
    obtain ⟨z,hz⟩ := frobeniusRatio_surjective (quadratic_rank p) s
    have hs := contra z
    change ν (ratio (z^p)) = ν (ratio z) at hs
    rw [map_pow,hz,torus_frobenius,map_inv] at hs
    change ((ν s)^2 : ℂˣ) = 1
    calc
      _ = (ν s)⁻¹ * ν s := by rw [sq,hs]
      _ = 1 := inv_mul_cancel _
  obtain ⟨ρ,scalar,unip,split,nonsplit⟩ := table p hp2 φ regular
  have ker (x : PlaneAut p) (hx : x ∈ f.ker) : ρ.character x = Module.finrank ℂ (Fin (p-1) → ℂ) := by
    obtain ⟨u,hu⟩ := (projectiveLinearAction_eq_one_iff x).mp (congrArg Subtype.val (MonoidHom.mem_ker.mp hx))
    rw [scalar x u hu]
    rw [show φ ((Units.map (algebraMap (ZMod p) K).toMonoidHom) u) = 1 from
      (congrArg ν (frobeniusRatio_base (quadratic_rank p) u)).trans (map_one ν)]
    simp
  let : Finite (PlaneAut p) := Finite.of_injective (fun B : PlaneAut p => (B : (ZMod p × ZMod p) → (ZMod p × ZMod p))) DFunLike.coe_injective
  obtain ⟨σ,hσ⟩ := descend_of_kernel_character f (projectiveLinearAction p).rangeRestrict_surjective ρ ker
  have char (x : PlaneAut p) : σ.character (f x)⁻¹ = ρ.character x⁻¹ := by
    rw [← map_inv]; exact congrArg (LinearMap.trace ℂ _) (hσ x⁻¹)
  refine ⟨σ,?_,?_,?_⟩
  · rw [← show f (Principal.translationLift p) = unipotentClass p from Subtype.ext Principal.translation_image]
    exact (char _).trans unip
  · intro a ha
    rw [← show f (Principal.dilationLift a) = splitDilation p a from Subtype.ext (Principal.dilation_image a)]
    exact (char _).trans (split a ha)
  · intro s hs
    obtain ⟨z,hz⟩ := frobeniusRatio_surjective (quadratic_rank p) s
    let B := quadraticMultiplication (quadratic_rank p) α hα z
    have image : f B = nonsplitClass α hα s := by
      apply Subtype.ext
      rw [← hz]
      exact quadraticMultiplication_projective _ _ _ _
    change σ.character (nonsplitClass α hα s)⁻¹ = -((ν s : ℂ) + (ν⁻¹ s : ℂ))
    rw [← image]
    apply (char B).trans
    apply (nonsplit α hα z (fun h => hs (hz.symm.trans h))).trans
    simp [φ,hz,torus_frobenius,add_comm]

theorem OrdinaryCuspidalTable.toCuspidal (table : OrdinaryCuspidalTable) : CuspidalRealizations := by
  classical
  intro p hp hp2
  choose σ hσ using cuspidalRow table hp2
  exact ⟨⟨σ,hσ⟩⟩

end Sarkozy.DLK
