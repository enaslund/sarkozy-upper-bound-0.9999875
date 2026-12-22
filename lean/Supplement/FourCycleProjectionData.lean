module

public import Supplement.FourCycleAction
public import Supplement.FourCycleConstituents
public import Supplement.FourCycleProjection

/-! Section 15 on the concrete ordered-pair representation. Spanning by the
elementary lifts and the multiplicity-one summands implies spectral containment. -/

@[expose] public section

namespace Sarkozy.DLK
open Finset Matrix LinearMap Representation
open scoped Classical

variable (p : ℕ) [Fact p.Prime]
abbrev PairSpace := Target.distinctPairs p → ℂ
local notation "Γ" => ProjectiveGroup p
noncomputable local instance : Fintype Γ := Fintype.ofFinite _

/-- The complex permutation representation on the ordered distinct projective pairs. -/
noncomputable def pairRep : Representation ℂ Γ (PairSpace p) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp (Matrix.permMatrixHom.comp (projectivePairAction p))

/-- The actual four-cycle matrix as an equivariant endomorphism. -/
noncomputable def pairOperator : IntertwiningMap (pairRep p) (pairRep p) where
  toLinearMap := ((fourCycleMat p).map Complex.ofReal).toLin'
  isIntertwining' g := by
    change _ ∘ₗ Matrix.toLin' _ = Matrix.toLin' _ ∘ₗ _
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul]
    exact congrArg Matrix.toLin' (fourCycleMat_commutes g).eq

theorem pair_trace (g : Γ) :
    LinearMap.trace ℂ _ ((pairOperator p).toLinearMap ∘ₗ pairRep p g) = fourCycleTwistedTrace g.val := by
  change LinearMap.trace ℂ _ (Matrix.toLin' _ ∘ₗ Matrix.toLin' _) = _
  rw [← Matrix.toLin'_mul, Matrix.trace_toLin'_eq]
  rfl

theorem pair_trace_class (k g : Γ) :
    fourCycleTwistedTrace (k*g*k⁻¹).val = fourCycleTwistedTrace g.val := by
  rw [← pair_trace p (k*g*k⁻¹), ← pair_trace p g]
  simp only [map_mul, ← Module.End.mul_eq_comp]
  let A := (pairOperator p).toLinearMap
  have hc : A * pairRep p k = pairRep p k * A := (pairOperator p).isIntertwining' k
  change LinearMap.trace ℂ _ (A * ((pairRep p k * pairRep p g) * pairRep p k⁻¹)) = _
  rw [← mul_assoc, ← mul_assoc, hc, mul_assoc (pairRep p k), trace_mul_comm,
    ← mul_assoc (pairRep p k⁻¹), ← map_mul, inv_mul_cancel, map_one, one_mul]

/-- Character information on general projective class functions. The variable
test function in this condition makes the character-table assertion independent
of the four-cycle operator. -/
inductive Series (p : ℕ) [Fact p.Prime] where
  | principal (μ : (ZMod p)ˣ →* ℂˣ) (hμ : μ^2 ≠ 1)
  | cuspidal (ν : NormOneTorus (ZMod p) (GaloisField p 2) →* ℂˣ) (hν : ν^2 ≠ 1)
  | steinbergTwist

variable {p}
local notation "K" => GaloisField p 2
local notation "U" => NormOneTorus (ZMod p) K
noncomputable local instance : Fintype K := Fintype.ofFinite _
attribute [local instance] torusFintype

def Series.constituent (α : K) (ha : FiniteField.frobeniusAlgHom (ZMod p) K α ≠ α) :
    Series p → Constituent p
  | .principal μ hμ => .principal μ hμ
  | .cuspidal ν hν => .cuspidal α ha ν hν
  | .steinbergTwist => .twistedSteinberg α ha

def Series.unipotent : Series p → ℂ
  | .principal _ _ => 1
  | .cuspidal _ _ => -1
  | .steinbergTwist => 0

noncomputable def Series.splitValue (a : (ZMod p)ˣ) : Series p → ℂ
  | .principal μ _ => (μ a : ℂ) + (μ⁻¹ a : ℂ)
  | .cuspidal _ _ => 0
  | .steinbergTwist => Sarkozy.Characters.chiC p (a : ZMod p)

noncomputable def Series.nonsplitValue (hp2 : p ≠ 2) (s : U) : Series p → ℂ
  | .principal _ _ => 0
  | .cuspidal ν _ => -((ν s : ℂ) + (ν⁻¹ s : ℂ))
  | .steinbergTwist => -(normOneParity hp2 s : ℂ)

noncomputable def Series.sample (c : Series p) (hp2 : p ≠ 2) (α : K)
    (ha : FiniteField.frobeniusAlgHom (ZMod p) K α ≠ α)
    (F : Equiv.Perm (Option (ZMod p)) → ℂ) : ℂ :=
  c.unipotent * F projectiveTranslation / p +
    (1/2 : ℂ) * ∑ a ∈ (univ : Finset (ZMod p)ˣ).erase 1,
      c.splitValue a * (F (projectiveDilation a) / ((p : ℂ)-1)) +
    (1/2 : ℂ) * ∑ s ∈ (univ : Finset U).erase 1,
      c.nonsplitValue hp2 s * (F (normOneProjectivePerm (quadratic_rank p) α ha s) / (p+1))

theorem Series.sample_trace (c : Series p) (hp2 : p ≠ 2) (α : K)
    (ha : FiniteField.frobeniusAlgHom (ZMod p) K α ≠ α) :
    c.sample hp2 α ha fourCycleTwistedTrace = (c.constituent α ha).value p hp2 := by
  cases c <;> simp only [sample, unipotent, splitValue, nonsplitValue, constituent, Constituent.value,
    one_mul, zero_mul, mul_zero, zero_div, sum_const_zero, add_zero, zero_add, neg_mul,
    Finset.sum_neg_distrib] <;> ring

/-- The constant vector and the symmetric and antisymmetric lifts of centered
real functions are the elementary generators used in the complex span. -/
inductive Elementary (p : ℕ) [Fact p.Prime] : PairSpace p → Prop where
  | one : Elementary p 1
  | add (f : Option (ZMod p) → ℝ) (hf : ∑ t, f t = 0) :
      Elementary p (fun x => ((firstLift f + secondLift f) x : ℂ))
  | sub (f : Option (ZMod p) → ℝ) (hf : ∑ t, f t = 0) :
      Elementary p (fun x => ((firstLift f - secondLift f) x : ℂ))

/-- A real column vector satisfying the eigenvector equation also satisfies it
after entrywise scalar extension to the complex pair space. -/
theorem pairOperator_ofReal {v : Target.distinctPairs p → ℝ} {r : ℝ}
    (hv : fourCycleMat p *ᵥ v = r • v) :
    (pairOperator p) (fun x => (v x : ℂ)) = (r : ℂ) • (fun x => (v x : ℂ)) := by
  ext1 x
  change (((fourCycleMat p).map Complex.ofReal) *ᵥ (Complex.ofReal ∘ v)) x = (r : ℂ) * v x
  have h := Complex.ofRealHom.map_mulVec (fourCycleMat p) v x
  change _ = _ at h
  rw [hv] at h
  exact h.symm.trans (by simp [Pi.smul_apply])

theorem Elementary.eigen (hp2 : p ≠ 2) {v : PairSpace p} (hv : Elementary p v) :
    ∃ c : Constituent p, (pairOperator p) v = c.value p hp2 • v := by
  cases hv with
  | one =>
    refine ⟨.constant, ?_⟩
    have h := pairOperator_ofReal (fourCycleMat_one hp2)
    change (pairOperator p) (fun _ => (1:ℂ)) = _
    simpa [Constituent.value, Pi.one_def] using h
  | add f hf =>
    refine ⟨.standardSym, ?_⟩
    simpa [Constituent.value] using (pairOperator_ofReal (fourCycleMat_centered_lifts hp2 f hf).1)
  | sub f hf =>
    have he : fourCycleMat p *ᵥ (firstLift f - secondLift f) = (0 : ℝ) • (firstLift f - secondLift f) := by
      rw [zero_smul]; exact (fourCycleMat_centered_lifts hp2 f hf).2
    exact ⟨.zeroMode, by simpa [Constituent.value] using pairOperator_ofReal he⟩

/-- The representation-family data from the group table involve dimensions of
intertwining spaces, characters on class functions, and spanning by images.
They contain no eigenvalue assertions. -/
structure PairDecomposition (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) where
  α : GaloisField p 2
  outside : FiniteField.frobeniusAlgHom (ZMod p) (GaloisField p 2) α ≠ α
  dim : Series p → ℕ
  rep : ∀ c : Series p, Representation ℂ (ProjectiveGroup p) (Fin (dim c) → ℂ)
  multiplicity : ∀ c, Module.finrank ℂ (IntertwiningMap (rep c) (pairRep p)) = 1
  classes : ∀ c (F : Equiv.Perm (Option (ZMod p)) → ℂ),
    (∀ k g : ProjectiveGroup p, F (k*g*k⁻¹).val = F g.val) → F 1 = 0 →
      (Fintype.card (ProjectiveGroup p) : ℂ)⁻¹ *
        ∑ g : ProjectiveGroup p, (rep c).character g⁻¹ * F g.val = c.sample hp2 α outside F
  spans : Submodule.span ℂ {v : PairSpace p | Elementary p v ∨
    ∃ (c : Series p) (f : IntertwiningMap (rep c) (pairRep p)) (x : Fin (dim c) → ℂ), f x = v} = ⊤

theorem PairDecomposition.classification {p : ℕ} [Fact p.Prime] {hp2 : p ≠ 2}
    (D : PairDecomposition p hp2) (r : ℝ) (hr : r ∈ spectrum ℝ (fourCycleMat p)) :
    ∃ c : Constituent p, (r : ℂ) = c.value p hp2 := by
  have hval (c : Series p) : characterTrace (D.rep c) (pairRep p) (pairOperator p).toLinearMap =
      (c.constituent D.α D.outside).value p hp2 := by
    unfold characterTrace
    simp_rw [pair_trace]
    exact (D.classes c _ (pair_trace_class p) fourCycleTwistedTrace_one).trans
      (c.sample_trace hp2 D.α D.outside)
  let T : Module.End ℂ (PairSpace p) := (pairOperator p).toLinearMap
  let S := Set.range (fun c : Constituent p => c.value p hp2)
  have hspan : (⨆ μ ∈ S, T.eigenspace μ) = ⊤ := by
    rw [eq_top_iff, ← D.spans, Submodule.span_le]
    rintro v (h | ⟨c,f,x,rfl⟩)
    · obtain ⟨c, he⟩ := h.eigen hp2
      exact Submodule.mem_iSup_of_mem (c.value p hp2)
        (Submodule.mem_iSup_of_mem (show c.value p hp2 ∈ S from ⟨c,rfl⟩)
          (Module.End.mem_eigenspace_iff.mpr he))
    · have he := multiplicityOne_trace_scalar (D.rep c) (pairRep p) (pairOperator p) (D.multiplicity c) f x
      rw [hval] at he
      exact Submodule.mem_iSup_of_mem _
        (Submodule.mem_iSup_of_mem (show (c.constituent D.α D.outside).value p hp2 ∈ S from ⟨_,rfl⟩)
          (Module.End.mem_eigenspace_iff.mpr he))
  have hr' : r ∈ spectrum ℝ (Matrix.toLinAlgEquiv' (fourCycleMat p)) := by
    rwa [AlgEquiv.spectrum_eq]
  obtain ⟨v, hev, hn⟩ := (Module.End.HasEigenvalue.of_mem_spectrum hr').exists_hasEigenvector
  have hc : T.HasEigenvalue (r : ℂ) :=
    Module.End.hasEigenvalue_of_hasEigenvector (x := fun i => (v i : ℂ))
      ⟨Module.End.mem_eigenspace_iff.mpr (pairOperator_ofReal (Module.End.mem_eigenspace_iff.mp hev)),
        fun hz => hn (by funext i; exact congrArg Complex.re (congrFun hz i))⟩
  have hmem : (r : ℂ) ∈ S := by
    by_contra h
    have hd := T.eigenspaces_iSupIndep.disjoint_biSup h
    rw [hspan, disjoint_top] at hd
    exact hc hd
  obtain ⟨c, h⟩ := hmem
  exact ⟨c,h.symm⟩

def PairDecompositions : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2), Nonempty (PairDecomposition p hp2)

theorem constituents_of_pairDecompositions (h : PairDecompositions) : ConstituentClassification := by
  intro p _ hp2 r hr
  obtain ⟨D⟩ := h p hp2
  exact D.classification r hr

end Sarkozy.DLK
