module

public import Supplement.PhysicalProductionSum
public import Supplement.PhysicalEnvelopeProduct

/-! Actual quadratic energies of the reference with all upper-block and tail-prime changes.
Only middle and clique changes and the middle Gram correction are absent. -/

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
local notation "hc" => index_coprime_block D

/-- The subset expansion of a product with changes only on the sites satisfying `P`. -/
theorem masked_product_le {T : Type} [Fintype T] [DecidableEq T] {X : T → Type}
    [∀ b, Fintype (X b)] [∀ b, DecidableEq (X b)] {J Ω : Type} [Fintype J] [Fintype Ω]
    (P : T → Prop) [DecidablePred P] (Jd : FiniteLaw J) (R : FiniteLaw Ω)
    (N Q : ∀ b, ((Slot → X b) → ℝ) →ₗ[ℝ] ℝ)
    (Z : J → Ω → (reservedCut.Half → ∀ b, X b) → ℝ) :
    Jd.expect (fun j => R.expect (fun ω => reservedCut.form
      (tensorLaw (fun b => N b + if P b then Q b else 0)) (Z j ω) (Z j ω))) ≤
    ∑ f ∈ univ.filter (fun f : T → Bool => ∀ b, f b = true → P b),
      Jd.expect (fun j => R.expect (fun ω => |reservedCut.form
        (tensorLaw (fun b => if f b then Q b else N b)) (Z j ω) (Z j ω)|)) := by
  classical
  rw [← FiniteLaw.expect_sum]
  apply Jd.expect_mono
  intro j
  rw [← FiniteLaw.expect_sum]
  apply R.expect_mono
  intro ω
  rw [form_tensorLaw_add_eq_sum, sum_filter]
  apply sum_le_sum
  intro f _
  split_ifs with h
  · have he : (fun b => if f b then (if P b then Q b else 0) else N b) =
        (fun b => if f b then Q b else N b) := by
      funext b
      cases hb : f b with
      | false => rfl
      | true => simp [h b hb]
    rw [he]
    exact le_abs_self _
  · push Not at h
    obtain ⟨b,hb,hn⟩ := h
    rw [tensorLaw_eq_zero_of_factor _ b (by simp [hb,hn])]
    rfl

/-- Use the source or target query embedding at all selected scales. -/
noncomputable def physicalEmbedding (left : Bool) : Chamber → reservedCut.Half :=
  if left then (productionData H).S.Q.u else (productionData H).S.Q.w

/-- The fixed interval is 0 for the source and 1 for the target. -/
noncomputable def physicalInterval (left : Bool) (active : Option (Finset Chamber)) : IntervalChoice :=
  active.map (fun S => (S,if left then 0 else 1))

/-- The exact revealed half-function used in the physical matching and wrapping energies. -/
noncomputable def physicalHalf (L : ℕ) (B : Finset ℤ) (left : Bool) (active : Option (Finset Chamber)) :=
  match active with
  | none => if left then TheoremCBlock.Structured.revealL hc D L B else TheoremCBlock.Structured.revealR hc D L B
  | some S => if left then (fun j => queryReveal (fun (_ : Chamber) => coordChain blockScale paperPr paperH) j
        (TheoremCBlock.wrapSourceHalf paperM0 blocks paperTail paperPr paperH hc (productionData H).S.Q.u L B S))
      else (fun j => queryReveal (fun (_ : Chamber) => coordChain blockScale paperPr paperH) j
        (TheoremCBlock.wrapTargetHalf paperM0 blocks paperTail paperPr paperH hc (productionData H).S.Q.w L B S))

theorem physicalHalf_energy (L : ℕ) (B : Finset ℤ) (left : Bool) (active : Option (Finset Chamber))
    (Λ : ∀ b : ScaleAtom L, TheoremCBlock.AtomMeasure paperM0 blocks paperTail L b)
    (j : Chamber → QueryDepth paperPr paperH) (ω : PhysicalQueryIndices) :
    |reservedCut.form (tensorLaw Λ) (physicalHalf H L B left active j ω) (physicalHalf H L B left active j ω)| =
      productionEnergy H L B Λ (physicalEmbedding H left) (physicalInterval left active) j ω := by
  cases active with
  | none =>
    cases left
    · rw [physicalHalf,ite_eq_right (by decide),EnvelopeInputsBlock.form_revealR hc D L B j ω (tensorLaw Λ)]
      exact congrArg abs (env_term_crt blocks hc D L (paper_pairwise L) B Λ (productionData H).S.Q.w j ω)
    · rw [physicalHalf,ite_eq_left (by decide),EnvelopeInputsBlock.form_revealL hc D L B j ω (tensorLaw Λ)]
      exact congrArg abs (env_term_crt blocks hc D L (paper_pairwise L) B Λ (productionData H).S.Q.u j ω)
  | some S =>
    cases left
    · simp only [physicalHalf,Bool.false_eq_true,↓reduceIte,TheoremCBlock.wrapTargetHalf]
      rw [queryReveal_productHalf,form_productHalf _ (productionData H).S.Q.hw (productionData H).S.Q.hw]
      exact congrArg abs (fix_term_crt_target blocks hc L (paper_pairwise L) B S Λ (productionData H).S.Q.w j ω)
    · simp only [physicalHalf,↓reduceIte,TheoremCBlock.wrapSourceHalf]
      rw [queryReveal_productHalf,form_productHalf _ (productionData H).S.Q.hu (productionData H).S.Q.hu]
      exact congrArg abs (fix_term_crt_source blocks hc L (paper_pairwise L) B S Λ (productionData H).S.Q.u j ω)

/-- Both source and target product energies, for random intervals and for every fixed interval
set, when the physical increments are present on the upper blocks and tail primes. -/
theorem production_upper_tail_products :
    ∃ c : ℝ, 0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (left : Bool) (active : Option (Finset Chamber)),
      let i := physicalInterval left active
      ProductEnergyAt physicalQueryLaw (PI) ((productionData H).R.law paperTail L)
        (fun b => open Classical in if upperOrTail L b then intervalIncrement H left i L b else 0)
        (physicalHalf H L B left active)
        (fun b => open Classical in if upperOrTail L b then intervalIncrementPrice H left i L b else 0)
        (intervalPrice i) (1 + scaleU blockScale M₀ Qc stageTau L) ((productionData H).Y L B)
        (c * (L:ℝ)^(-cancellationDecay) * density (blockScale*L) B)) := by
  classical
  obtain ⟨c,hc₀,h⟩ := production_upper_tail_sum H
  refine ⟨c,hc₀,?_⟩
  filter_upwards [h] with L hL
  intro C hC hind B hB hY left active
  let i := physicalInterval left active
  have hinj : Injective (physicalEmbedding H left) := by
    cases left
    · exact (productionData H).S.Q.hw
    · exact (productionData H).S.Q.hu
  have ht := hL C hC hind B hB hY (physicalEmbedding H left) hinj left i
  have hh := masked_product_le (upperOrTail L) physicalQueryLaw (PI) ((productionData H).R.law paperTail L)
    (intervalIncrement H left i L) (physicalHalf H L B left active)
  apply hh.trans
  refine le_trans ?_ ht
  apply sum_le_sum
  intro f _
  apply physicalQueryLaw.expect_mono
  intro j
  apply (PI).expect_mono
  intro ω
  apply le_of_eq
  exact physicalHalf_energy H L B left active (BracketEnergy.termLaw D L (intervalIncrement H left i L) f (fun _ => false)) j ω

end Sarkozy.RecordInduction.Selected.Repair
