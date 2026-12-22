module

public import Supplement.PhysicalEnvelopeIdentificationMixture
public import Supplement.PhysicalEnvelopeIdentificationRepair

/-! The uncorrected twelve-query graph mixture. Its observed one-slot and query-pair
marginals are exact. Recovery of the two prescribed full half marginals is separate. -/

@[expose] public section

namespace Sarkozy.RecordInduction.TailIdentification

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperComparison Sarkozy.TailPrices
  Sarkozy.PartVRecords Sarkozy.Mixing Sarkozy.Labellings

variable {p : ℕ} [Fact p.Prime] (hW : WeilBound (ZMod p)) (hp : (81*10^12 : ℝ) ≤ p)

theorem folded_ne_changed (t : PType × PType) (φ : t.1.Pat × t.2.Pat) :
    paperFate (false,⟨t,φ⟩) ≠ .changed := by
  unfold paperFate
  split <;> simp

noncomputable def rawReplacements : Replacements (p := p)
  | (true,⟨t,φ⟩), h => rawEmission t φ hW hp h
  | (false,⟨t,φ⟩), h => (folded_ne_changed t φ h).elim

theorem rawReplacements_support (i : UpIdx) (h : paperFate i = .changed) :
    OnTwelve (rawReplacements hW hp i h) := by
  obtain ⟨a,⟨t,φ⟩⟩ := i
  cases a
  · exact ((folded_ne_changed t φ) h).elim
  · exact raw_accepts t φ hW hp h

theorem rawReplacements_invariant (i : UpIdx) (h : paperFate i = .changed) :
    AffineInvariant p (rawReplacements hW hp i h).weight := by
  obtain ⟨a,⟨t,φ⟩⟩ := i
  cases a
  · exact ((folded_ne_changed t φ) h).elim
  · apply affineInvariant_of_expect
    intro α hα β H
    simp only [rawReplacements,rawEmission,expect_emit]
    exact graphLaw_expect_affine _ _ hα β (fun y => H (y ∘ upEmission (t.1.pat φ.1) (t.2.pat φ.2)))

variable (hne : TailNonempty p)

noncomputable def rawTwelveLaw := twelveLaw hne (rawReplacements hW hp)

theorem rawTwelveLaw_marginals :
    OnTwelve (rawTwelveLaw hW hp hne) ∧ HasUniformMarginals (rawTwelveLaw hW hp hne) ∧
    ∀ (b : Bool) (v : ZMod 6) (x y : ZMod p),
      srcWeight (TraceMixing.pairJoint (rawTwelveLaw hW hp hne) (paperSource b v) (paperTarget b v)) (x,y) =
        omegaWeight p x y := by
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hp
  exact ⟨twelveLaw_support hne _ (rawReplacements_support hW hp),
    twelveLaw_uniform hne _ (rawReplacements_invariant hW hp),
    twelveLaw_pair hne hp2 _ (rawReplacements_support hW hp) (rawReplacements_invariant hW hp)⟩

end Sarkozy.RecordInduction.TailIdentification
