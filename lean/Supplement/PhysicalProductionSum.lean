module

public import Supplement.PhysicalProductionReference
public import Supplement.PhysicalProductionLarge

/-! The complete sum of actual matched or wrapped upper and tail changes against the physical
reference. The small terms have their exact subset prices. The discarded large-conductor
subsets are bounded after summation. -/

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

/-- The selections made only among the upper blocks and tail primes. -/
noncomputable def upperTailChoices (L : ℕ) : Finset (ScaleAtom L → Bool) :=
  open Classical in univ.filter (fun f => ∀ b, f b = true → upperOrTail L b)

theorem intervalIncrementPrice_nonneg (left : Bool) (i : IntervalChoice) (L : ℕ) (b : ScaleAtom L) :
    0 ≤ intervalIncrementPrice H left i L b := by
  cases i with
  | some p => exact TheoremCBlock.Structured.wrapPrice_nonneg D L b
  | none =>
    cases left
    · exact TheoremCBlock.Structured.envPriceR_nonneg D L b
    · exact TheoremCBlock.Structured.envPriceL_nonneg D L b

theorem intervalPrice_sum (left : Bool) (i : IntervalChoice) (L : ℕ) :
    ∑ b, intervalIncrementPrice H left i L b ≤ max (productionData H).ME.T ((productionData H).CL.S + (productionData H).CL.A) := by
  cases i with
  | some p => exact (wrapPrice_total D L).trans (le_max_right ..)
  | none =>
    cases left
    · exact ((productionData H).ME.TR_total L).trans (le_max_left ..)
    · exact ((productionData H).ME.TL_total L).trans (le_max_left ..)

theorem intervalChange (left : Bool) (i : IntervalChoice) (L : ℕ) (b : ScaleAtom L) :
    productionChangeAt H L b (intervalIncrement H left i L b) := by
  cases i with
  | some p => exact Or.inl rfl
  | none =>
    cases left
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)

set_option linter.constructorNameAsVariable false in
/-- The actual changed and reserved norms, with their combined square conductor, cost
the product of the two selected price families. -/
theorem intervalPairPrice (left : Bool) (i : IntervalChoice) (L : ℕ)
    (f g : ScaleAtom L → Bool) (hg : g ∈ validChoices f) :
    selectionVariation L (termSet f g) (BracketEnergy.termLaw D L (intervalIncrement H left i L) f g) *
        ((stepR (mods L) (termSet f g) 1 : ℕ) : ℝ)^decay ≤
      (∏ b, if f b then intervalIncrementPrice H left i L b else 1) *
      ∏ b, if g b then (productionData H).GB.uprice L b else 1 := by
  have ha : 0 ≤ decay := by norm_num [decay]
  have hs := hselF_of_parity D (prefix_pairwise (paper_pairwise L))
    (parity_blockPaperStandingAt _ decay ha recordIndex) (hsel_blockPaperStandingAt _ decay ha recordIndex) L
  have hQ (b) : (∑ z, |lawDensity (intervalIncrement H left i L b) z|) *
      ((leastSquare (mods L b):ℕ):ℝ)^decay ≤ intervalIncrementPrice H left i L b := by
    cases i with
    | some p => exact wrapInc_price_le D L b (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hs b)
    | none =>
      cases left
      · exact envIncR_price_le D L b (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hs b)
      · exact envIncL_price_le D L b (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hs b)
  simp only [validChoices,mem_filter,mem_univ,true_and] at hg
  have hp := termPrice_le D L (paper_pairwise L) (intervalIncrement H left i L) (intervalIncrementPrice H left i L) f g
    (by simp only [validChoices,mem_filter,mem_univ,true_and]; exact hg) hQ
    (fun b => recLaw_price_le D L b (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hs b))
  simpa only [selectionVariation] using hp

private theorem intervalSubsetPrice (left : Bool) (i : IntervalChoice) (L : ℕ) (f : ScaleAtom L → Bool) :
    selectionVariation L (termSet f (fun _ => false))
        (BracketEnergy.termLaw D L (intervalIncrement H left i L) f (fun _ => false)) *
        ((stepR (mods L) (termSet f (fun _ => false)) 1 : ℕ) : ℝ)^decay ≤
      ∏ b, if f b then intervalIncrementPrice H left i L b else 1 := by
  simpa only [Bool.false_eq_true, ↓reduceIte,prod_const_one,mul_one] using
    intervalPairPrice H left i L f (fun _ => false) (by simp [validChoices])

theorem residue_price_absorb {V R P a m Y e : ℝ} (hV : 0 ≤ V) (hR : 1 ≤ R)
    (hP : V*R ≤ P) (ha : 0 ≤ a) (hm : 0 ≤ m) (hY : 0 ≤ Y) (he : 0 ≤ e) :
    V * (a * (R*m) * Y + e) ≤ (a*m*Y + e) * P := by
  have h1 := mul_le_mul_of_nonneg_left hP (mul_nonneg (mul_nonneg ha hm) hY)
  have hVP := (le_mul_of_one_le_right hV hR).trans hP
  have h2 := mul_le_mul_of_nonneg_left hVP he
  linarith only [h1,h2]

include H in
theorem intervalPrice_pos (i : IntervalChoice) : 0 ≤ intervalPrice i := by
  have hr : 0 ≤ paperRIAt decay := (productionData H).S.index.hR_I
  cases i with
  | some p =>
    exact pow_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hr) _
  | none => exact pow_nonneg hr _

/-- The product of the selected price factors on the upper blocks and tail primes. -/
noncomputable def upperTailPrice (left : Bool) (i : IntervalChoice) (L : ℕ) : ℝ :=
  open Classical in ∏ b, (1 + if upperOrTail L b then intervalIncrementPrice H left i L b else 0)

theorem filter_product {T : Type} [Fintype T] [DecidableEq T]
    (P : T → Prop) [DecidablePred P] (u : T → ℝ) :
    (∑ f ∈ univ.filter (fun f : T → Bool => ∀ b, f b = true → P b), ∏ b, if f b then u b else 1) =
      ∏ b, (1 + if P b then u b else 0) := by
  classical
  let m (b) := if P b then u b else 0
  have key (f : T → Bool) :
      (if (∀ b, f b = true → P b) then ∏ b, if f b then u b else 1 else 0) =
      ∏ b, if f b then m b else 1 := by
    split_ifs with hf
    · apply prod_congr rfl
      intro b _
      cases hb : f b with
      | false => rfl
      | true => simp [m,hf b hb]
    · push Not at hf
      obtain ⟨b,hb,hn⟩ := hf
      exact (prod_eq_zero (mem_univ b) (by simp [m,hb,hn])).symm
  rw [sum_filter]
  calc _ = ∑ f : T → Bool, ∏ b, if f b then m b else 1 := sum_congr rfl fun f _ => key f
       _ = ∏ b, ∑ x : Bool, if x then m b else 1 := (Fintype.prod_sum (fun b (x : Bool) => if x then m b else 1)).symm
       _ = _ := prod_congr rfl fun b _ => by simp [m,add_comm]

theorem upperTailPrice_eq (left : Bool) (i : IntervalChoice) (L : ℕ) :
    (∑ f ∈ upperTailChoices L, ∏ b, if f b then intervalIncrementPrice H left i L b else 1) =
      upperTailPrice H left i L := by
  classical
  exact filter_product (upperOrTail L) (intervalIncrementPrice H left i L)

theorem upperTailPrice_le (left : Bool) (i : IntervalChoice) (L : ℕ) :
    upperTailPrice H left i L ≤ Real.exp (max (productionData H).ME.T ((productionData H).CL.S + (productionData H).CL.A)) := by
  classical
  let m (b : ScaleAtom L) := if upperOrTail L b then intervalIncrementPrice H left i L b else 0
  have hm (b) : 0 ≤ m b := by dsimp only [m]; split_ifs <;> first | exact intervalIncrementPrice_nonneg H left i L b | rfl
  refine (Sarkozy.DensityChain.prod_one_add_le_exp univ m (fun b _ => hm b)).trans (Real.exp_le_exp.mpr ?_)
  exact (sum_le_sum fun b _ => show m b ≤ intervalIncrementPrice H left i L b by
    dsimp only [m]; split_ifs <;> first | rfl | exact intervalIncrementPrice_nonneg H left i L b).trans
    (intervalPrice_sum H left i L)

private theorem large_summand (L : ℕ) (f : ScaleAtom L → Bool) (en : (ScaleAtom L → Bool) → ℝ)
    (hn : ∀ g, 0 ≤ en g)
    (hag : ((blockScale*L:ℕ):ℝ)^stageTau < ∏ b, if f b then productionConductor L b else 1) :
    en (fun _ => false) ≤ ∑ g ∈ largeReservedChoices L f, en g := by
  classical
  apply single_le_sum (fun k _ => hn k)
  simpa [largeReservedChoices,validChoices] using hag

set_option linter.constructorNameAsVariable false in
/-- The complete upper and tail change expansion, including the unchanged factor and every
conductor size, with its exact product of upper and tail prices. -/
theorem production_upper_tail_sum :
    ∃ c : ℝ, 0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (u : Chamber → reservedCut.Half), Injective u → ∀ (left : Bool) (i : IntervalChoice),
      (∑ f ∈ upperTailChoices L, physicalQueryLaw.expect (fun j => (PI).expect
        (productionEnergy H L B (BracketEnergy.termLaw D L (intervalIncrement H left i L) f (fun _ => false)) u i j))) ≤
      (1 + scaleU blockScale M₀ Qc stageTau L) * intervalPrice i * (productionData H).Y L B *
        upperTailPrice H left i L + c * (L:ℝ)^(-cancellationDecay) * density (blockScale*L) B) := by
  classical
  obtain ⟨c₀,hc₀,hempty⟩ := production_reference_energy H
  obtain ⟨c₁,hc₁,hsmall⟩ := production_small_energies H
  obtain ⟨c₂,hc₂,hlarge⟩ := production_large_energy_sum H
  let c := max c₀ c₁
  let cap := Real.exp (max (productionData H).ME.T ((productionData H).CL.S+(productionData H).CL.A))
  have hc : 0 ≤ c := hc₀.trans (le_max_left ..)
  refine ⟨cap*c+c₂,add_nonneg (mul_nonneg (Real.exp_nonneg _) hc) hc₂,?_⟩
  filter_upwards [hempty,hsmall,hlarge,eventually_ge_atTop 1] with L h₀ h₁ h₂ hL
  intro C hC hind B hB hY u hu left i
  specialize h₀ C hC hind B hB hY u hu i
  specialize h₁ C hC hind B hB hY
  specialize h₂ B u left i
  let M := (1 + scaleU blockScale M₀ Qc stageTau L) * intervalPrice i * (productionData H).Y L B
  let α := density (blockScale*L) B
  let err := (L:ℝ)^(-(1/250:ℝ)) * α
  let en (f g : ScaleAtom L → Bool) := physicalQueryLaw.expect (fun j => (PI).expect
    (productionEnergy H L B (BracketEnergy.termLaw D L (intervalIncrement H left i L) f g) u i j))
  let pr (f : ScaleAtom L → Bool) := ∏ b, if f b then intervalIncrementPrice H left i L b else 1
  let rest (f : ScaleAtom L → Bool) := ∑ g ∈ largeReservedChoices L f, en f g
  have hEn (f g) : 0 ≤ en f g := physicalQueryLaw.expect_nonneg (fun j => (PI).expect_nonneg
    fun ω => abs_nonneg _)
  have hrest (f) : 0 ≤ rest f := sum_nonneg fun g _ => hEn f g
  have hpr (f) : 0 ≤ pr f := prod_nonneg fun b _ => by
    split_ifs <;> first | exact intervalIncrementPrice_nonneg H left i L b | exact zero_le_one
  have hα : 0 ≤ α := density_nonneg _ _
  have herr : 0 ≤ err := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hα
  have hscale : 0 ≤ 1 + scaleU blockScale M₀ Qc stageTau L := by linarith [scaleU_nonneg blockScale M₀ Qc stageTau L]
  have hYpos : 0 ≤ (productionData H).Y L B := (Param.counterexample_pos params hC hY).le
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg hscale (intervalPrice_pos H i)) hYpos
  have hkey (f : ScaleAtom L → Bool) (hf : f ∈ upperTailChoices L) :
      en f (fun _ => false) ≤ (M+c*err)*pr f + rest f := by
    let g₀ : ScaleAtom L → Bool := fun _ => false
    let es := termSet f g₀
    have hmem (b) : b ∈ es ↔ f b = true := by simp [es,termSet,g₀]
    by_cases hag : ((blockScale*L:ℕ):ℝ)^stageTau < ∏ b, if f b then productionConductor L b else 1
    · have hle : en f (fun _ => false) ≤ rest f := large_summand L f (en f) (hEn f) hag
      exact hle.trans (le_add_of_nonneg_left (mul_nonneg (add_nonneg hM (mul_nonneg hc herr)) (hpr f)))
    apply le_add_of_le_of_nonneg _ (hrest f)
    by_cases hn : es.Nonempty
    · let Λ := BracketEnergy.termLaw D L (intervalIncrement H left i L) f g₀
      have hP := intervalSubsetPrice H left i L f
      have hV : 0 ≤ selectionVariation L es Λ := prod_nonneg fun b _ => sum_nonneg fun _ _ => abs_nonneg _
      have hR : 1 ≤ ((stepR (mods L) es 1:ℕ):ℝ)^decay :=
        Real.one_le_rpow (by exact_mod_cast (leastSquare_pos _ : 1 ≤ stepR (mods L) es 1)) (by norm_num [decay])
      simp only [upperTailChoices, mem_filter, mem_univ, true_and] at hf
      have hsub (b) (hb : b ∈ es) : upperOrTail L b := hf b ((hmem b).mp hb)
      have hchange (b) (hb : b ∈ es) : productionChangeAt H L b (Λ b) := by
        have he : Λ b = intervalIncrement H left i L b := by simp [Λ,BracketEnergy.termLaw,(hmem b).mp hb]
        rw [he]
        exact intervalChange H left i L b
      have hbudget : (∏ b, ((if b ∈ es then atomQ blocks paperTail paperPP paperEP L b else 1 : ℕ) : ℝ)) ≤
          ((blockScale*L:ℕ):ℝ)^stageTau := by
        rw [prod_termSet_cast]
        simpa only [g₀,Bool.or_false,productionConductor] using le_of_not_gt hag
      have ht := h₁ es Λ hn hsub hchange (termLaw_off D L _ f g₀) hbudget u hu i
      have hb := residue_price_absorb hV hR hP hscale (intervalPrice_pos H i) hYpos (mul_nonneg hc₁ herr)
      have hm : M+c₁*err ≤ M+c*err := add_le_add_right (mul_le_mul_of_nonneg_right (le_max_right c₀ c₁) herr) M
      apply le_trans _ (mul_le_mul_of_nonneg_right hm (hpr f))
      apply le_trans _ hb
      simpa only [en,Λ,err,α,mul_assoc] using ht
    · have hf₀ : f = g₀ := by
        funext b
        cases hb : f b with
        | false => rfl
        | true => exact (hn ⟨b,(hmem b).mpr hb⟩).elim
      rw [hf₀]
      have he : BracketEnergy.termLaw D L (intervalIncrement H left i L) g₀ (fun _ => false) =
          (productionData H).R.law paperTail L := by funext b; rfl
      have hp : pr g₀ = 1 := by simp [pr,g₀]
      rw [hp,mul_one]
      dsimp only [en]
      rw [he]
      rw [mul_assoc c₀] at h₀
      exact h₀.trans (add_le_add_right (mul_le_mul_of_nonneg_right (le_max_left c₀ c₁) herr) M)
  have hproducts : (∑ f ∈ upperTailChoices L, pr f) = upperTailPrice H left i L := upperTailPrice_eq H left i L
  have hsum : (∑ f ∈ upperTailChoices L, rest f) ≤ c₂ * (L:ℝ)^(-cancellationDecay) * α :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun f _ _ => hrest f)).trans h₂
  have hprice := upperTailPrice_le H left i L
  have ht : (L:ℝ)^(-(1/250:ℝ)) ≤ (L:ℝ)^(-cancellationDecay) := Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hL) (by norm_num [cancellationDecay])
  have hfinal : c*err*upperTailPrice H left i L ≤ cap*c*((L:ℝ)^(-cancellationDecay))*α := by
    calc _ ≤ c*err*cap := mul_le_mul_of_nonneg_left hprice (mul_nonneg hc herr)
         _ = (cap*c)*((L:ℝ)^(-(1/250:ℝ)))*α := by dsimp only [err]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (mul_nonneg (Real.exp_nonneg _) hc)) hα
  calc (∑ f ∈ upperTailChoices L, en f fun _ => false) ≤ ∑ f ∈ upperTailChoices L, ((M+c*err)*pr f+rest f) :=
         sum_le_sum hkey
       _ = (M+c*err)*upperTailPrice H left i L + ∑ f ∈ upperTailChoices L, rest f := by
         rw [sum_add_distrib,← mul_sum,hproducts]
       _ ≤ _ := by
         rw [add_mul]
         exact (add_le_add (add_le_add_right hfinal (M*upperTailPrice H left i L)) hsum).trans_eq (by dsimp only [M,α]; ring)

end Sarkozy.RecordInduction.Selected.Repair
