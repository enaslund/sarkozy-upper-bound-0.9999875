module

public import Supplement.PhysicalProductionGram
public import Supplement.PhysicalProductionProduct

/-! Quadratic inclusion and wrapping energies for the physical positive Gram background `Ñ₀`,
with all upper and tail increments. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PaperFrame Sarkozy.Functional
  Sarkozy.DensityChain Sarkozy.DensityChain2 Sarkozy.Comparison Sarkozy.Structured
  Sarkozy.FourierArithmetic Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper
  Sarkozy.TheoremC Sarkozy.BracketEnergy Sarkozy.IndexSupport Sarkozy.RecordInduction.BlockClosing

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "D" => productionData H
local notation "blocks" => paperAtomMap blockMap
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP
local notation "PI" => FiniteLaw.uniform PhysicalQueryIndices

private theorem reserved_form_le {T : Type} [Fintype T] [DecidableEq T] {X : T → Type}
    [∀ b, Fintype (X b)] [∀ b, DecidableEq (X b)] (f : T → Bool)
    (N Q R : ∀ b, ((Slot → X b) → ℝ) →ₗ[ℝ] ℝ) (Z : (reservedCut.Half → ∀ b, X b) → ℝ) :
    |reservedCut.form (tensorLaw (fun b => if f b then Q b else N b + R b)) Z Z| ≤
      ∑ g ∈ validChoices f, |reservedCut.form
        (tensorLaw (fun b => if f b then Q b else if g b then R b else N b)) Z Z| := by
  classical
  rw [tensorLaw_ite_add_eq_sum,← sum_subset (subset_univ (validChoices f)) (fun g _ hg => bracketTerm_eq_zero f g Q N R hg)]
  unfold ReflectionCut.form
  rw [LinearMap.sum_apply]
  apply (abs_sum_le_sum_abs _ _).trans_eq
  exact sum_congr rfl fun g hg => by rw [bracketTerm_eq_valid f g Q N R hg]

/-- The complete physical energy on eligible changes over the positive Gram background,
for either interval convention and both query embeddings. -/
theorem production_gram_products_on (P : ∀ L, ScaleAtom L → Prop) (hP : UnitChangeSites H P) :
    ∃ c : ℝ, 0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (left : Bool) (active : Option (Finset Chamber)),
      let i := physicalInterval left active
      ProductEnergyAt physicalQueryLaw (PI) ((productionData H).GB.N₀ L)
        (fun b => open Classical in if P L b then intervalIncrement H left i L b else 0)
        (physicalHalf H L B left active)
        (fun b => open Classical in if P L b then intervalIncrementPrice H left i L b else 0)
        (intervalPrice i) (Real.exp (productionData H).GB.U₀ * (1+scaleU blockScale M₀ Qc stageTau L))
        ((productionData H).Y L B) (c*(L:ℝ)^(-cancellationDecay)*density (blockScale*L) B)) := by
  classical
  obtain ⟨c,hc,h⟩ := production_gram_sum_on H P hP
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with L hL
  intro C hC hind B hB hY left active
  let i := physicalInterval left active
  let Z := physicalHalf H L B left active
  let Q := intervalIncrement H left i L
  have hinj : Injective (physicalEmbedding H left) := by
    cases left
    · exact (productionData H).S.Q.hw
    · exact (productionData H).S.Q.hu
  have ht := hL C hC hind B hB hY (physicalEmbedding H left) hinj left i
  have hh := masked_product_le (P L) physicalQueryLaw (PI) ((productionData H).GB.N₀ L) Q Z
  apply hh.trans
  refine le_trans ?_ ht
  apply sum_le_sum
  intro f _
  rw [← FiniteLaw.expect_sum]
  apply physicalQueryLaw.expect_mono
  intro j
  rw [← FiniteLaw.expect_sum]
  apply (PI).expect_mono
  intro ω
  have hN : (productionData H).GB.N₀ L = fun b => muLaw D L b + recLaw D L b := funext (N₀_eq D L)
  rw [hN]
  apply (reserved_form_le f (muLaw D L) Q (recLaw D L) (Z j ω)).trans_eq
  apply sum_congr rfl
  intro g _
  exact physicalHalf_energy H L B left active (BracketEnergy.termLaw D L Q f g) j ω

/-- For the actual positive Gram background the complete quadratic tensor, on each side and
at every random or fixed interval, costs the original `exp U₀` factor and the exact prices
of the upper blocks and tail primes. -/
theorem production_gram_products :
    ∃ c : ℝ, 0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (left : Bool) (active : Option (Finset Chamber)),
      let i := physicalInterval left active
      ProductEnergyAt physicalQueryLaw (PI) ((productionData H).GB.N₀ L)
        (fun b => open Classical in if upperOrTail L b then intervalIncrement H left i L b else 0)
        (physicalHalf H L B left active)
        (fun b => open Classical in if upperOrTail L b then intervalIncrementPrice H left i L b else 0)
        (intervalPrice i) (Real.exp (productionData H).GB.U₀ * (1+scaleU blockScale M₀ Qc stageTau L))
        ((productionData H).Y L B) (c*(L:ℝ)^(-cancellationDecay)*density (blockScale*L) B)) :=
  production_gram_products_on H upperOrTail (unit_upper_tail H)

end Sarkozy.RecordInduction.Selected.Repair
