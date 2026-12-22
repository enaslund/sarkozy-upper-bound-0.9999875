module

public import Supplement.PhysicalUpperLinePatternPrime

/-! One changed LR record and one changed RL record suffice to test all
eight corrected record prices. The reductions use the actual band-specific
full law and the full tests of each emitted half. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair.DenseRecords

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.BlockSpecPaper Sarkozy.HsumProof
open Sarkozy.UpperComparison Sarkozy.RecordInduction.UpperRepair Sarkozy.Labellings
open Sarkozy.ComparisonLawPaper Sarkozy.CancellationSteps Sarkozy.MainTarget Sarkozy.BlockAnchor Sarkozy.FirstStagePaper

/-- The LR representative has matching pattern (0,2); the RL representative
has matching pattern (0,2). Each belongs to the changed schedule. -/
def representative : (s : Bool) → pattern (LineSwap.state s)
  | false => ((),(0,2))
  | true => ((0,2),())

theorem representative_changed (s : Bool) :
    upperFate (ordinary (LineSwap.state s) (representative s))=.changed := by cases s <;> decide +kernel

variable {w : Target.Weil} {A : LocalInputs} (D : Corrections w A)

theorem same_prime_law (b : UpperPrice.UpperBlock) (s : Bool) (φ ψ : pattern (LineSwap.state s))
    (hφ : upperFate (ordinary _ φ)=.changed) (hψ : upperFate (ordinary _ ψ)=.changed) :
    primeLaw D b s φ hφ = primeLaw D b s ψ hψ := by
  cases s <;> rfl

theorem same_full_law (b : UpperPrice.UpperBlock) (s : Bool) (φ ψ : pattern (LineSwap.state s))
    (hφ : upperFate (ordinary _ φ)=.changed) (hψ : upperFate (ordinary _ ψ)=.changed) :
    (law D b s φ hφ).law=(law D b s ψ hψ).law := by
  rw [law_tensor,law_tensor,same_prime_law D b s φ ψ hφ hψ]

/-- The two individual-prime tests, one for each distinct corrected law in
a band. Both the symmetric and skew prices use that law. -/
def RepresentativeSignedPrices : Prop :=
  ∀ b s, Nonempty (EmittedTensor.SignedBounds (representative s) (primes b.2.val) (upperNe w (upperConfig A b))
    (primeLaw D b s (representative s) (representative_changed s))
    (fun skew => perRecord b.1 (LineSwap.state s) skew * BlockSpecPaper.blockScale b.2.val))

theorem representative_signed_iff : RepresentativeSignedPrices D ↔ SignedPrimePrices D := by
  constructor
  · intro h b s φ hc
    obtain ⟨g⟩ := h b s
    rw [same_prime_law D b s φ (representative s) hc (representative_changed s)]
    exact ⟨LinePattern.transferSigned s φ (representative s) _ _ _ _ g⟩
  · exact fun h b s => h b s (representative s) (representative_changed s)

/-- A direct block test of the representatives, for arbitrary tests on the
whole block, can be used in place of the eight block tests. -/
def RepresentativePrices : Prop :=
  ∀ (b : UpperPrice.UpperBlock) (s : Bool),
    let φ := representative s
    let pr := primes b.2.val
    let hn := upperNe w (upperConfig A b)
    let B := observedForm pr hn φ (law D b s φ (representative_changed s)).law
    let norm := observedNorm pr hn φ
    let r := BlockSpecPaper.blockScale b.2.val
    ∀ f g, |(B f g+B g f)/2| ≤ perRecord b.1 (LineSwap.state s) false*r*norm f*norm g ∧
      |(B f g-B g f)/2| ≤ perRecord b.1 (LineSwap.state s) true*r*norm f*norm g

theorem representative_block_iff : RepresentativePrices D ↔ Prices D := by
  constructor
  · intro h b s φ hc
    dsimp only
    intro f g
    let ψ := representative s
    let re := LinePattern.reindex (X:=BlockLabel (primes b.2.val)) s φ ψ
    have p := h b s (f ∘ re) (g ∘ re)
    rw [same_full_law D b s φ ψ hc (representative_changed s)]
    simpa only [re,ψ,LinePattern.form_reindex,LinePattern.norm_reindex] using p
  · exact fun h b s => h b s (representative s) (representative_changed s)

end Sarkozy.RecordInduction.Selected.Repair.DenseRecords
