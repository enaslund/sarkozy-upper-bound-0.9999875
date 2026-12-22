module

public import Supplement.PhysicalEnvelopeIdentificationDensity
public import Sarkozy.TailCorrelations.Tail

/-! The old and repaired halves of the twelve-query tail record, and its normalized
mixture on the manuscript schedule. -/
@[expose] public section

namespace Sarkozy.RecordInduction.TailIdentification

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperComparison Sarkozy.TailPrices
  Sarkozy.PartVRecords Sarkozy.Mixing Sarkozy.Labellings Sarkozy.F7Repair Sarkozy.TailCorrelations

variable {p : ℕ} [Fact p.Prime] (w : Target.Weil) (h4 : P4 ≤ p) (hne : TailNonempty p)

abbrev tailWeil := weilBound_of_target w p (ne_two_of_P4 p h4)
omit [Fact p.Prime] in
theorem tailLarge (h4 : P4 ≤ p) : (81*10^12 : ℝ) ≤ p := threshold_le_P4.trans (by exact_mod_cast h4)

abbrev RecordCorrections :=
  ∀ (t : PType × PType) (φ : t.1.Pat × t.2.Pat) (hc : paperFate (true,⟨t,φ⟩) = .changed),
    CorrectionData t φ (tailWeil w h4) (tailLarge h4) hc (hne:=hne)

variable (D : RecordCorrections w h4 hne)

noncomputable def correctedGraph (t : PType × PType) (φ : t.1.Pat × t.2.Pat)
    (hc : paperFate (true,⟨t,φ⟩) = .changed) : TailF7Graph hne t φ where
  Q := projectedQueries t φ
  hQ j := queryPairs_subset_twelve _ _ (recQ_mem t φ j)
  hN := raw_nonempty t φ (tailWeil w h4) (tailLarge h4) hc
  D := D t φ hc
  ρold := rhoHat * tailR p
  ρold_nonneg := rhoHat_r_nonneg
  old_corr := oldCorr w h4 hne t

noncomputable def correctedReplacements : Replacements (p := p)
  | (true,⟨t,φ⟩), h =>
    emit (correctedGraph w h4 hne D t φ h).toTailF7.data.lam (upEmission (t.1.pat φ.1) (t.2.pat φ.2))
  | (false,⟨t,φ⟩), h => (folded_ne_changed t φ h).elim

theorem corrected_support (i : UpIdx) (h : paperFate i = .changed) :
    OnTwelve (correctedReplacements w h4 hne D i h) := by
  obtain ⟨a,⟨t,φ⟩⟩ := i
  cases a
  · exact ((folded_ne_changed t φ) h).elim
  · exact (corrected_halves_and_queries t φ (tailWeil w h4) (tailLarge h4) h (D t φ h)).2.2

theorem corrected_invariant (i : UpIdx) (h : paperFate i = .changed) :
    AffineInvariant p (correctedReplacements w h4 hne D i h).weight := by
  obtain ⟨a,⟨t,φ⟩⟩ := i
  cases a
  · exact ((folded_ne_changed t φ) h).elim
  · exact (correctedGraph w h4 hne D t φ h).toTailF7.rep_inv

/-- All 94 corrected records have each prescribed full old-half law. -/
theorem corrected_halves (t : PType × PType) (φ : t.1.Pat × t.2.Pat)
    (hc : paperFate (true,⟨t,φ⟩) = .changed) :
    let μ := (correctedGraph w h4 hne D t φ hc).toTailF7.data.lam
    (∀ f, μ.expect (fun y => f (lay0 y)) = (oldHalf (tailOld p hne t)).expect f) ∧
    (∀ g, μ.expect (fun y => g (lay1 y)) = (oldHalf (tailOld p hne t)).expect g) := by
  have h := corrected_halves_and_queries t φ (tailWeil w h4) (tailLarge h4) hc (D t φ hc)
  exact ⟨h.1,h.2.1⟩

theorem corrected_mixture_marginals :
    let μ := twelveLaw hne (correctedReplacements w h4 hne D)
    OnTwelve μ ∧ HasUniformMarginals μ ∧ ∀ (b : Bool) (v : ZMod 6) (x y : ZMod p),
      srcWeight (TraceMixing.pairJoint μ (paperSource b v) (paperTarget b v)) (x,y) = omegaWeight p x y :=
  ⟨twelveLaw_support hne _ (corrected_support w h4 hne D),
    twelveLaw_uniform hne _ (corrected_invariant w h4 hne D),
    twelveLaw_pair hne (ne_two_of_P4 p h4) _ (corrected_support w h4 hne D) (corrected_invariant w h4 hne D)⟩

end Sarkozy.RecordInduction.TailIdentification
