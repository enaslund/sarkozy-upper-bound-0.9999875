module

public import Supplement.PhysicalSelectedTaggedBound
public import Supplement.PhysicalProductionSharpProducts
import all Supplement.PhysicalSelectedJointVarianceExterior

/-! Uniform first-stage replacement for a family of signed channel tags.
Every tagged word has its own exact conductor price. The arbitrary word
filter may depend jointly on its support and on its active tags. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.PaperFrame Sarkozy.DensityFibre
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production
  Sarkozy.FourierArithmetic Sarkozy.Structured Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice
  Sarkozy.OpsVariance Sarkozy.Variance Sarkozy.Functional Sarkozy.DensityChain2 Sarkozy.DensityChain Sarkozy.IndexSupport
  Sarkozy.FirstStagePaper Sarkozy.MiddleRecords Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityUpgrade
  Sarkozy.TheoremCBlock Sarkozy.PartVRecords Sarkozy.EnvelopeSteps Sarkozy.ClassInputsPaper
open Classical
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "D" => productionData H
local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP
local notation "Fₗ" => blockLift paperM0 blocks paperTail
local notation "AtomLaw" => TheoremCBlock.AtomMeasure paperM0 blocks paperTail

private theorem masks_background :
    ∃c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (D).Y (fun L B =>
      ∀ (Q : ∀a,AtomLaw L a) (p : ScaleAtom L → ℝ), (∀a,IsPositiveRecord (Q a)) →
      (∀a,mass (Q a) ≤ LargeSums.incPrice (D) L a) → (∀a,RecordMoment (Q a) params.densityExponent) →
      (∀a,0 ≤ p a) → (∀a,mass (Q a)*((leastSquare (mods L a):ℕ):ℝ)^decay ≤ p a) →
      ∀ S : Finset (ScaleAtom L → Bool),
      (∑f∈S,|diagonalIntegral (tensorLaw fun a=>if f a then Q a else (D).GB.N L a) (Fₗ L B)-
        diagonalIntegral (tensorLaw fun a=>if f a then Q a else (D).GB.N₀ L a) (Fₗ L B)|) ≤
        (((1+scaleU blockScale M₀ Qc stageTau L)*(D).Y L B)*(D).GB.Rerr)*(∑f∈S,∏a,if f a then p a else 1)+remainder c L B) := by
  obtain ⟨c,hc,ht⟩ := production_gram_error_subfamilies_on H (fun _ _ => True)
  refine ⟨c,hc,?_⟩
  filter_upwards [ht] with L hL
  intro C hC hi B hB hY Q p hQ hcap hm hp hpr S
  have h := (hL C hC hi B hB hY true (some ∅) Q p hQ hcap (fun a _=>hm a) hp hpr).2.2 S (fun _ _ _ _=>trivial)
  simp only [whole_selected,physicalInterval,ite_true,Option.map_some,intervalPrice,card_empty,pow_zero,mul_one] at h
  exact h.trans_eq (by unfold remainder;ring)

open RecordMixture in
/-- Sum absolute errors over any selected set of colored spectator words,
even when the number of available sites grows with the induction scale. -/
theorem physical_tagged_background {T : Type} [Fintype T] [Nonempty T] :
    ∃c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (D).Y (fun L B =>
      ∀(K : ∀a,T → AtomLaw L a) (P : (ScaleAtom L → Option T) → Prop),
      (∀a t,IsPositiveRecord (K a t)) → (∀a t,RecordMoment (K a t) params.densityExponent) →
      (∀a,(∑t,mass (K a t)) ≤ LargeSums.incPrice (D) L a) →
      (∑o∈univ.filter P,|RecordMixture.taggedEnergy K ((D).GB.N L) (Fₗ L B) o-RecordMixture.taggedEnergy K ((D).GB.N₀ L) (Fₗ L B) o|) ≤
        (((1+scaleU blockScale M₀ Qc stageTau L)*(D).Y L B)*(D).GB.Rerr)*
          (∑o∈univ.filter P,partialWeight (fun a t=>mass (K a t)*((leastSquare (mods L a):ℕ):ℝ)^decay) o)+remainder c L B) := by
  obtain ⟨c,hc,ht⟩ := masks_background H
  refine ⟨c,hc,?_⟩
  filter_upwards [ht] with L hL
  intro C hC hi B hB hY K P hK hm cap
  apply colored_gram (J:=ScaleAtom L) (T:=T) (X:=BlockLabel paperM0 blocks paperTail L) ((D).GB.N L) ((D).GB.N₀ L) (Fₗ L B)
    (((1+scaleU blockScale M₀ Qc stageTau L)*(D).Y L B)*(D).GB.Rerr) (remainder c L B) params.densityExponent
    (LargeSums.incPrice (D) L) (fun a=>((leastSquare (mods L a):ℕ):ℝ)^decay)
    (fun _=>Real.rpow_nonneg (Nat.cast_nonneg _) _) _ K P hK hm cap
  intro Q p pq pc pm pp pv S
  exact hL C hC hi B hB hY Q p pq pc pm pp pv S

end Sarkozy.RecordInduction.Selected.Repair
