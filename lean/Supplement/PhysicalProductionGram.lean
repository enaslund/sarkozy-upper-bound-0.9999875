module

public import Supplement.PhysicalProductionReserved
public import Supplement.PhysicalProductionMask

/-! The positive reserved Gram correction at every middle block can be selected together with
arbitrary upper changes and twelve-query tail increments in the density induction. -/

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
local notation "mods" => crtModuli paperM0 blocks paperTail
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP
local notation "PI" => FiniteLaw.uniform PhysicalQueryIndices

variable (P : ∀ L, ScaleAtom L → Prop) (hP : UnitChangeSites H P)

include hP in
set_option linter.constructorNameAsVariable false in
private theorem term_record (L : ℕ) (left : Bool) (i : IntervalChoice) (f g : ScaleAtom L → Bool)
    (hf : ∀ b, f b = true → P L b) (b : ScaleAtom L) (hb : f b = true ∨ g b = true) :
    let K := BracketEnergy.termLaw D L (intervalIncrement H left i L) f g b
    IsPositiveRecord K ∧ (∀ hv : 0 < totalVariation (lawDensity K),
      MixedLpBound (variationLaw _ hv) (72/params.densityExponent) 1) := by
  classical
  cases he : f b with
  | false =>
    have hg := hb.resolve_left (by simp [he])
    simp only [BracketEnergy.termLaw,he,hg,Bool.false_eq_true,↓reduceIte]
    exact ⟨isPositiveRecord_recLaw D L b,production_reserved_moments H L b⟩
  | true =>
    simp only [BracketEnergy.termLaw,he,↓reduceIte]
    have hch := intervalChange H left i L b
    constructor
    · rcases hch with hh|hh|hh
      · rw [hh]; exact isPositiveRecord_wrapInc D L b
      · rw [hh]; exact isPositiveRecord_envIncL D L b
      · rw [hh]; exact isPositiveRecord_envIncR D L b
    · exact hP L b (hf b he) _ hch

include hP in
set_option linter.constructorNameAsVariable false in
/-- Small selections on sites with proved local moments pay their actual prices, including
the empty pair and all reserved records. -/
theorem production_small_gram_terms_on :
    ∃ c : ℝ, 0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (u : Chamber → reservedCut.Half), Injective u → ∀ (left : Bool) (i : IntervalChoice)
        (f g : ScaleAtom L → Bool), (∀ b, f b = true → P L b) →
        (∀ b, g b = true → f b = false) →
        (∏ b, if (f b || g b) then productionConductor L b else 1) ≤ ((blockScale*L:ℕ):ℝ)^stageTau →
      physicalQueryLaw.expect (fun j => (PI).expect
        (productionEnergy H L B (BracketEnergy.termLaw D L (intervalIncrement H left i L) f g) u i j)) ≤
        ((1+scaleU blockScale M₀ Qc stageTau L) * intervalPrice i * (productionData H).Y L B +
          c * (L:ℝ)^(-(1/250:ℝ)) * density (blockScale*L) B) *
        ((∏ b, if f b then intervalIncrementPrice H left i L b else 1) *
          ∏ b, if g b then (productionData H).GB.uprice L b else 1)) := by
  classical
  obtain ⟨c₀,h₀,href⟩ := production_reference_energy H
  obtain ⟨c₁,h₁,hsmall⟩ := production_small_from_moments H
  let c := max c₀ c₁
  refine ⟨c,h₀.trans (le_max_left ..),?_⟩
  filter_upwards [href,hsmall] with L hb hs
  intro C hC hind B hB hY u hu left i f g hf hg hlg
  let es := termSet f g
  let Λ := BracketEnergy.termLaw D L (intervalIncrement H left i L) f g
  let M := (1+scaleU blockScale M₀ Qc stageTau L) * intervalPrice i * (productionData H).Y L B
  let err := (L:ℝ)^(-(1/250:ℝ)) * density (blockScale*L) B
  have herr : 0 ≤ err := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (density_nonneg _ _)
  have hf0 : 0 ≤ ∏ b, if f b then intervalIncrementPrice H left i L b else 1 := prod_nonneg
    (fun b _ => by split_ifs <;> first | exact intervalIncrementPrice_nonneg H left i L b | exact zero_le_one)
  have hg0 : 0 ≤ ∏ b, if g b then (productionData H).GB.uprice L b else 1 := prod_nonneg
    (fun b _ => by split_ifs <;> first | exact BracketEnergy.uprice_nonneg D L b | exact zero_le_one)
  by_cases hn : es.Nonempty
  · have hbudget : (∏ b, ((if b ∈ es then atomQ blocks paperTail paperPP paperEP L b else 1 : ℕ) : ℝ)) ≤
        ((blockScale*L:ℕ):ℝ)^stageTau := by
      rw [prod_termSet_cast]
      exact hlg
    have hbrec (b) (h : b ∈ es) := term_record H P hP L left i f g hf b (by
      simp only [es,termSet,mem_filter,mem_univ,true_and] at h
      exact h)
    have hh := hs C hC hind B hB hY es Λ hn (fun b h => (hbrec b h).1) (fun b h => (hbrec b h).2)
      (termLaw_off D L _ f g) hbudget u hu i
    have hscale : 0 ≤ 1+scaleU blockScale M₀ Qc stageTau L := by linarith [scaleU_nonneg blockScale M₀ Qc stageTau L]
    have hV : 0 ≤ selectionVariation L es Λ := prod_nonneg fun b _ => sum_nonneg fun _ _ => abs_nonneg _
    have hR : 1 ≤ ((stepR (mods L) es 1 : ℕ):ℝ)^decay := Real.one_le_rpow
      (by exact_mod_cast (leastSquare_pos _ : 1 ≤ stepR (mods L) es 1)) (by norm_num [decay])
    have hp := intervalPairPrice H left i L f g (by simp only [validChoices,mem_filter,mem_univ,true_and]; exact hg)
    have hprice := residue_price_absorb hV hR hp hscale (intervalPrice_pos H i)
      (Param.counterexample_pos params hC hY).le (mul_nonneg h₁ herr)
    have hmono := add_le_add_right (mul_le_mul_of_nonneg_right (le_max_right c₀ c₁) herr) M
    rw [mul_assoc c]
    refine (hh.trans ?_).trans (mul_le_mul_of_nonneg_right hmono (mul_nonneg hf0 hg0))
    simpa only [M,err,mul_assoc] using hprice
  · have hboth (b) : f b = false ∧ g b = false := by
      have h : b ∉ es := fun h => hn ⟨b,h⟩
      simpa only [es,termSet,mem_filter,mem_univ,true_and,not_or,Bool.not_eq_true] using h
    have he : Λ = (productionData H).R.law paperTail L := by
      funext b
      exact termLaw_off D L _ f g b (fun h => hn ⟨b,h⟩)
    change physicalQueryLaw.expect (fun j => (PI).expect (productionEnergy H L B Λ u i j)) ≤ _
    rw [he]
    simp only [fun b => (hboth b).1,fun b => (hboth b).2,Bool.false_eq_true,↓reduceIte,prod_const_one,mul_one]
    have hh := hb C hC hind B hB hY u hu i
    rw [mul_assoc c₀] at hh
    rw [mul_assoc c]
    exact hh.trans (add_le_add_right (mul_le_mul_of_nonneg_right (le_max_left c₀ c₁) herr) M)

private theorem aggregate_small_large {T : Type} (s : Finset T) (p : T → Prop) [DecidablePred p]
    (E P : T → ℝ) (hP : ∀ x, 0 ≤ P x) (h : ∀ x ∈ s, ¬p x → E x ≤ P x) :
    ∑ x ∈ s, E x ≤ ∑ x ∈ s, P x + ∑ x ∈ s.filter p, E x := by
  rw [sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  split_ifs with hlarge
  · exact le_add_of_nonneg_left (hP x)
  · rw [add_zero]
    exact h x hx hlarge

include hP in
set_option linter.constructorNameAsVariable false in
/-- Sum over all eligible changes and all positive reserved records at every conductor size. -/
theorem production_gram_sum_on :
    ∃ c : ℝ, 0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (u : Chamber → reservedCut.Half), Injective u → ∀ (left : Bool) (i : IntervalChoice),
      (∑ f ∈ siteChoices P L, ∑ g ∈ validChoices f,
        physicalQueryLaw.expect (fun j => (PI).expect
          (productionEnergy H L B (BracketEnergy.termLaw D L (intervalIncrement H left i L) f g) u i j))) ≤
      (Real.exp (productionData H).GB.U₀ * (1+scaleU blockScale M₀ Qc stageTau L)) *
        intervalPrice i * (productionData H).Y L B * sitePrice H P left i L +
        c * (L:ℝ)^(-cancellationDecay) * density (blockScale*L) B) := by
  classical
  obtain ⟨c₁,hc₁,hs⟩ := production_small_gram_terms_on H P hP
  obtain ⟨c₂,hc₂,hl⟩ := production_large_energy_sum H
  let U := Real.exp (productionData H).GB.U₀
  let cap := Real.exp (max (productionData H).ME.T ((productionData H).CL.S+(productionData H).CL.A))
  have hU : 0 ≤ U := Real.exp_nonneg _
  have hcap : 0 ≤ cap := Real.exp_nonneg _
  let c := c₁*U*cap + c₂
  refine ⟨c,add_nonneg (mul_nonneg (mul_nonneg hc₁ hU) hcap) hc₂,?_⟩
  filter_upwards [hs,hl,eventually_ge_atTop 1] with L hs hl hL
  intro C hC hind B hB hY u hu left i
  specialize hs C hC hind B hB hY u hu left i
  specialize hl B u left i
  let α := density (blockScale*L) B
  let M := (1+scaleU blockScale M₀ Qc stageTau L)*intervalPrice i*(productionData H).Y L B
  let err := c₁*(L:ℝ)^(-(1/250:ℝ))*α
  let W (f : ScaleAtom L → Bool) := ∏ b, if f b then intervalIncrementPrice H left i L b else 1
  let R (g : ScaleAtom L → Bool) := ∏ b, if g b then (productionData H).GB.uprice L b else 1
  let en (f g : ScaleAtom L → Bool) := physicalQueryLaw.expect (fun j => (PI).expect
    (productionEnergy H L B (BracketEnergy.termLaw D L (intervalIncrement H left i L) f g) u i j))
  let rest (f : ScaleAtom L → Bool) := ∑ g ∈ largeReservedChoices L f, en f g
  have hα : 0 ≤ α := density_nonneg _ _
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (by linarith [scaleU_nonneg blockScale M₀ Qc stageTau L])
    (intervalPrice_pos H i)) (Param.counterexample_pos params hC hY).le
  have herr : 0 ≤ err := mul_nonneg (mul_nonneg hc₁ (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hα
  have hW (f) : 0 ≤ W f := prod_nonneg fun b _ => by
    split_ifs <;> first | exact intervalIncrementPrice_nonneg H left i L b | exact zero_le_one
  have hR (g) : 0 ≤ R g := prod_nonneg fun b _ => by
    split_ifs <;> first | exact BracketEnergy.uprice_nonneg D L b | exact zero_le_one
  have hEn (f g) : 0 ≤ en f g := physicalQueryLaw.expect_nonneg fun _ => (PI).expect_nonneg fun _ => abs_nonneg _
  have hrest (f) : 0 ≤ rest f := sum_nonneg fun g _ => hEn f g
  have hfSum (f : ScaleAtom L → Bool) (hf : f ∈ siteChoices P L) :
      (∑ g ∈ validChoices f, en f g) ≤ ((M+err)*U) * W f + rest f := by
    simp only [siteChoices,mem_filter,mem_univ,true_and] at hf
    apply (aggregate_small_large (validChoices f) (fun g => ((blockScale*L:ℕ):ℝ)^stageTau <
      ∏ b, if (f b || g b) then productionConductor L b else 1) (en f) (fun g => (M+err)*(W f*R g))
      (fun g => mul_nonneg (add_nonneg hM herr) (mul_nonneg (hW f) (hR g))) (by
        intro g hg hn
        simp only [validChoices,mem_filter,mem_univ,true_and] at hg
        exact hs f g hf hg (le_of_not_gt hn))).trans
    apply add_le_add_left
    calc ∑ g ∈ validChoices f, (M+err)*(W f*R g) = ((M+err)*W f)*∑ g ∈ validChoices f, R g := by
           simp only [mul_assoc,mul_sum]
         _ ≤ ((M+err)*W f)*U := mul_le_mul_of_nonneg_left
           (sum_valid_prod_le_exp f ((productionData H).GB.uprice L) (BracketEnergy.uprice_nonneg D L)
             ((productionData H).GB.U₀_total L)) (mul_nonneg (add_nonneg hM herr) (hW f))
         _ = _ := by ring
  have hsumW : (∑ f ∈ siteChoices P L, W f) = sitePrice H P left i L := sitePrice_eq H P left i L
  have hsumrest : (∑ f ∈ siteChoices P L, rest f) ≤ c₂*(L:ℝ)^(-cancellationDecay)*α :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun f _ _ => hrest f)).trans hl
  have ht : (L:ℝ)^(-(1/250:ℝ)) ≤ (L:ℝ)^(-cancellationDecay) := Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hL) (by norm_num [cancellationDecay])
  have he : err*U*sitePrice H P left i L ≤ (c₁*U*cap)*(L:ℝ)^(-cancellationDecay)*α := by
    calc _ ≤ err*U*cap := mul_le_mul_of_nonneg_left (sitePrice_le H P left i L) (mul_nonneg herr hU)
         _ = (c₁*U*cap)*(L:ℝ)^(-(1/250:ℝ))*α := by dsimp only [err]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (mul_nonneg (mul_nonneg hc₁ hU) hcap)) hα
  calc (∑ f ∈ siteChoices P L, ∑ g ∈ validChoices f, en f g) ≤
          ∑ f ∈ siteChoices P L, (((M+err)*U)*W f+rest f) := sum_le_sum hfSum
       _ = M*U*sitePrice H P left i L + err*U*sitePrice H P left i L +
           ∑ f ∈ siteChoices P L, rest f := by rw [sum_add_distrib,← mul_sum,hsumW]; ring
       _ ≤ _ := (add_le_add (add_le_add_right he (M*U*sitePrice H P left i L)) hsumrest).trans_eq
         (by dsimp only [M,U,c,α]; ring)

set_option linter.constructorNameAsVariable false in
/-- Each small valid pair of upper/tail and reserved choices has its two exact scalar prices
before summing, including every middle reserved atom and the completely empty pair. -/
theorem production_small_gram_terms :
    ∃ c : ℝ, 0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (u : Chamber → reservedCut.Half), Injective u → ∀ (left : Bool) (i : IntervalChoice)
        (f g : ScaleAtom L → Bool), (∀ b, f b = true → upperOrTail L b) →
        (∀ b, g b = true → f b = false) →
        (∏ b, if (f b || g b) then productionConductor L b else 1) ≤ ((blockScale*L:ℕ):ℝ)^stageTau →
      physicalQueryLaw.expect (fun j => (PI).expect
        (productionEnergy H L B (BracketEnergy.termLaw D L (intervalIncrement H left i L) f g) u i j)) ≤
        ((1+scaleU blockScale M₀ Qc stageTau L) * intervalPrice i * (productionData H).Y L B +
          c * (L:ℝ)^(-(1/250:ℝ)) * density (blockScale*L) B) *
        ((∏ b, if f b then intervalIncrementPrice H left i L b else 1) *
          ∏ b, if g b then (productionData H).GB.uprice L b else 1)) :=
  production_small_gram_terms_on H upperOrTail (unit_upper_tail H)

set_option linter.constructorNameAsVariable false in
/-- All positive-middle-Gram, upper and tail choices at all conductor sizes. The middle Gram
records pay the exponentiated reserved budget. The other costs are the exact interval and
upper/tail product prices. -/
theorem production_gram_sum :
    ∃ c : ℝ, 0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (u : Chamber → reservedCut.Half), Injective u → ∀ (left : Bool) (i : IntervalChoice),
      (∑ f ∈ upperTailChoices L, ∑ g ∈ validChoices f,
        physicalQueryLaw.expect (fun j => (PI).expect
          (productionEnergy H L B (BracketEnergy.termLaw D L (intervalIncrement H left i L) f g) u i j))) ≤
      (Real.exp (productionData H).GB.U₀ * (1+scaleU blockScale M₀ Qc stageTau L)) *
        intervalPrice i * (productionData H).Y L B * upperTailPrice H left i L +
        c * (L:ℝ)^(-cancellationDecay) * density (blockScale*L) B) :=
  production_gram_sum_on H upperOrTail (unit_upper_tail H)

end Sarkozy.RecordInduction.Selected.Repair
