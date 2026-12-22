module

public import Supplement.PhysicalUpperLERepair

/-! In the upper record family the six degree-two LE patterns use the
four prescribed dense components. The old marginal equations and sharp
observed form bounds enter at the specific physical laws. -/

@[expose] public section

open Finset

namespace Sarkozy.RecordInduction.UpperRepair.LE
open Sarkozy.PartV Sarkozy.PartVRecords Sarkozy.Labellings Sarkozy.UpperComparison

variable {ι : Type} [Fintype ι] [DecidableEq ι] {pr : ι → ℕ} [∀ i, Fact (pr i).Prime]
  (hne : UpperNonempty pr)

noncomputable def oldMarginal (i : ι) : FiniteLaw (Half (pr i)) :=
  (graphLaw (fieldGraph .L .E (Fin 2)) (hne.two .L .E i)).map (half · 0)

/-- The two correction potentials and the analytic output of the dense
transport repair for each prime and each of the four softenings. -/
structure Potentials (φ : Pattern) where
  f : ∀ i, Fin 4 → Vec (pr i) → ℝ
  g : ∀ i, Fin 4 → Vec (pr i) → ℝ
  cap : ι → Fin 4 → ℝ
  two_cap : ∀ i j, 2*cap i j < 1
  f_bound : ∀ i j x, |f i j x| ≤ cap i j
  g_bound : ∀ i j z, |g i j z| ≤ cap i j
  row : ∀ i j x, ∑ z, weight (hne.one .L .E i) φ j (f i j) (g i j) (splitLayers.symm (x,z)) =
    (oldMarginal hne i).weight x
  col : ∀ i j z, ∑ x, weight (hne.one .L .E i) φ j (f i j) (g i j) (splitLayers.symm (x,z)) =
    (oldMarginal hne i).weight z

variable {hne} {φ : Pattern} (P : Potentials hne φ)

omit [Fintype ι] [DecidableEq ι] in
theorem Potentials.correction_nonneg (i : ι) (j : Fin 4) (x z : Vec (pr i)) :
    0 ≤ 1 + P.f i j (center x) + P.g i j (center z) := by
  linarith [(abs_le.mp (P.f_bound i j (center x))).1,
    (abs_le.mp (P.g_bound i j (center z))).1, P.two_cap i j]

noncomputable def Potentials.component (i : ι) (j : Fin 4) : PrimeLayerLaw (pr i) state ((),φ) :=
  primeComponent (hne.one .L .E i) φ j (P.f i j) (P.g i j) (P.correction_nonneg i j)
    (mass_of_rows _ _ _ _ _ _ (P.row i j))

omit [Fintype ι] [DecidableEq ι] in
/-- Both half marginals of the component agree with the actual old one. -/
theorem Potentials.component_marginals (i : ι) (j : Fin 4) :
    (∀ x, ∑ z, (P.component i j).law.weight (splitLayers.symm (x,z)) = (oldMarginal hne i).weight x) ∧
    (∀ z, ∑ x, (P.component i j).law.weight (splitLayers.symm (x,z)) = (oldMarginal hne i).weight z) :=
  ⟨P.row i j,P.col i j⟩

noncomputable def Potentials.law (k : Fin 310) : LayerLaw pr hne state ((),φ) :=
  blockLaw hne k φ P.f P.g P.correction_nonneg P.row

theorem Potentials.law_eq (k : Fin 310) : P.law k = LayerLaw.paperLE k P.component := rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Convex mixing inside a prime preserves each of the two actual old
marginals at either of the paper's exact weight vectors. -/
theorem Potentials.prime_mixture_marginals (k : Fin 310) (i : ι) :
    let M := layerMixture (fun j => (leWeight k j:ℝ))
      (fun j => by exact_mod_cast leWeight_nonneg k j) (by exact_mod_cast leWeight_sum k)
      (fun j => (P.component i j).law)
    (∀ x, ∑ z, M.weight (splitLayers.symm (x,z)) = (oldMarginal hne i).weight x) ∧
    (∀ z, ∑ x, M.weight (splitLayers.symm (x,z)) = (oldMarginal hne i).weight z) := by
  intro M
  have hw : ∑ j, (leWeight k j:ℝ) = 1 := by exact_mod_cast leWeight_sum k
  constructor
  · intro x
    simp only [M, layerMixture]
    rw [sum_comm]
    simp only [← mul_sum, (P.component_marginals i _).1, ← sum_mul, hw, one_mul]
  · intro z
    simp only [M, layerMixture]
    rw [sum_comm]
    simp only [← mul_sum, (P.component_marginals i _).2, ← sum_mul, hw, one_mul]

/-- The observed symmetric and skew estimates are evaluated on the actual
band-specific tensor of prime-local mixtures. -/
structure ObservedBounds (k : Fin 310) (r cs ca : ℝ) : Prop where
  sym : ∀ F G, |(observedForm (t := state) pr hne ((),φ) (P.law k).law F G +
      observedForm (t := state) pr hne ((),φ) (P.law k).law G F)/2| ≤
    cs*r*observedNorm (t := state) pr hne ((),φ) F * observedNorm (t := state) pr hne ((),φ) G
  skew : ∀ F G, |(observedForm (t := state) pr hne ((),φ) (P.law k).law F G -
      observedForm (t := state) pr hne ((),φ) (P.law k).law G F)/2| ≤
    ca*r*observedNorm (t := state) pr hne ((),φ) F * observedNorm (t := state) pr hne ((),φ) G

section Records

variable (k : Fin 310) (r : ℝ) (cs ca : UpIdx → ℝ)
    (hcs : ∀ ρ, 0 ≤ cs ρ) (hca : ∀ ρ, 0 ≤ ca ρ)
    (ps : ∀ φ : Pattern, Potentials hne φ)
    (hb : ∀ φ, ObservedBounds (ps φ) k r (cs (ordinary state ((),φ))) (ca (ordinary state ((),φ))))
    (others : ∀ t φ, t ≠ state → upperFate (ordinary t φ) = .changed →
      Layer pr hne r t φ (cs (ordinary t φ)) (ca (ordinary t φ)))

/-- Select the six dense LE laws inside the upper comparison family. Its
other changed patterns can be constructed independently. -/
noncomputable def records : Records pr hne r where
  cs := cs
  ca := ca
  cs_nonneg := hcs
  ca_nonneg := hca
  layer t φ hc := by
    by_cases h : t = state
    · subst t
      rcases φ with ⟨⟨⟩,φ⟩
      exact ⟨(ps φ).law k, (hb φ).sym, (hb φ).skew⟩
    · exact others t φ h hc

theorem ordinary_changed : ∀ φ : Pattern, upperFate (ordinary state ((),φ)) = .changed := by
  decide +kernel

/-- The selected emitted record is the prescribed primewise mixture,
including both the component probabilities and the four softenings. -/
theorem records_newLaw (φ : Pattern) :
    (records k r cs ca hcs hca ps hb others).newLaw (ordinary state ((),φ)) =
      emit ((ps φ).law k).law (upEmission (PType.L.pat ()) (PType.R.pat φ)) := by
  change (if h : upperFate (ordinary state ((),φ)) = .changed then _ else _) = _
  rw [dite_eq_left (ordinary_changed φ)]
  simp [records]

end Records

end Sarkozy.RecordInduction.UpperRepair.LE
