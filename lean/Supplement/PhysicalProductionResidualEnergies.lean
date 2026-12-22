module

public import Supplement.PhysicalProductionUncovered
public import Supplement.PhysicalProductionSharpProducts

/-! The physical energy endpoint requires estimates only on nonempty choices
of the two outstanding sorts of atoms. The covered product is paid for by
the selected mixed moments and the actual conductor estimate. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.Structured Sarkozy.TheoremC Sarkozy.BracketEnergy
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.PaperFrame Sarkozy.FourierArithmetic
  Sarkozy.Functional Sarkozy.DensityChain Sarkozy.DensityChain2 Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper
  Sarkozy.IndexSupport Sarkozy.Comparison
open scoped Topology

private theorem split_price {a b B P P₀ u d z M Y C C' err : ℝ}
    (ha : a ≤ (d*(1+u))*M*Y*P₀+C*err)
    (hb : b ≤ ((1+u)*(B*P-d*P₀)+z*P)*M*Y+C'*err) :
    a+b ≤ (B+(B*u+z))*M*Y*P+(C+C')*err :=
  (add_le_add ha hb).trans_eq (by ring)

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (S : MiddleSideInputs hW A ChosenMiddle.prices)
  {d : LedgerInputs.Channel → ℝ}

variable (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour)
  ChosenMiddle.prices) (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U S))) d)

local notation "D" => productionData H
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP
local notation "PI" => FiniteLaw.uniform PhysicalQueryIndices

/-- Restricting the signed middle refinement to the block atoms preserves the
entire record. At every other atom the replacement set and both index types
already are empty. -/
theorem blockRefinement_middle {I : PrefixFamily hW hMR hFour A} (R : MiddleRefinements I) :
    blockRefinement (refinementOfMiddle I R) = refinementOfMiddle I R := by
  let G := refinementOfMiddle I R
  have r : (fun L b => if keepBlock L b then G.repl L b else ∅) = G.repl := by
    funext L b
    rcases b with (q|b)|j <;> rfl
  have kl : (fun L b (k : G.IK L b) => if keepBlock L b then G.kL L b k else 0) = G.kL := by
    funext L b
    rcases b with (q|b)|j
    · exact funext fun k => Empty.elim k
    · rfl
    · exact funext fun k => Empty.elim k
  have kr : (fun L b (k : G.IK L b) => if keepBlock L b then G.kR L b k else 0) = G.kR := by
    funext L b
    rcases b with (q|b)|j
    · exact funext fun k => Empty.elim k
    · rfl
    · exact funext fun k => Empty.elim k
  change (G.restrictAtoms fun L b => keepBlock L b) = G
  unfold EnvelopesPaper.EnvelopeRefinement.restrictAtoms
  congr

set_option maxRecDepth 4096 in
private theorem productEnergies_of_intervals (z' : ℕ → ℝ) (hz' : ∀ L, 0 ≤ z' L)
    (ht : Tendsto z' atTop (𝓝 0)) (c : ℝ) (hc : 0 ≤ c)
    (Hprod : Param.AtCounterexamples params (productionData H).Y (fun L B => ∀ (left : Bool)
      (active : Option (Finset Chamber)), (∀ X, active = some X → X ≠ ∅) →
      let i := physicalInterval left active
      ProductEnergyAt physicalQueryLaw PI ((productionData H).GB.N L) (intervalIncrement H left i L)
        (physicalHalf H L B left active) (intervalIncrementPrice H left i L) (intervalPrice i)
        ((productionData H).B+z' L) ((productionData H).Y L B) (remainder (c) L B))) :
    let F := withAtomPrices (physical H (summability H)) (atomPrices H (summability H))
    F.FixedProductEnergies ∧ F.UniformProductEnergies := by
  intro F
  have hD : F.toData = D := rfl
  have hN L : F.toData.GB.N L = (productionData H).GB.N L := rfl
  have hRI : (productionData H).S.index.R_I = paperRIAt decay := rfl
  have fixInc (l : Bool) (X : Finset Chamber × ZMod blockScale) (L : ℕ) :
      intervalIncrement H l (some X) L = TheoremCBlock.Structured.wrapInc D L := by funext b; rfl
  have fixPrice (l : Bool) (X : Finset Chamber × ZMod blockScale) (L : ℕ) :
      intervalIncrementPrice H l (some X) L = TheoremCBlock.Structured.wrapPrice D L := by funext b; rfl
  have matchL L : intervalIncrement H true none L = TheoremCBlock.Structured.envIncL D L := by funext b; rfl
  have matchR L : intervalIncrement H false none L = TheoremCBlock.Structured.envIncR D L := by funext b; rfl
  have priceL L : intervalIncrementPrice H true none L = TheoremCBlock.Structured.envPriceL D L := by funext b; rfl
  have priceR L : intervalIncrementPrice H false none L = TheoremCBlock.Structured.envPriceR D L := by funext b; rfl
  constructor <;> refine ⟨z',hz',ht,c,hc,?_⟩ <;>
    filter_upwards [Hprod] with L hL <;> intro C hC hind B hB hY
  · intro T hn
    have hT : ∀ X, some T = some X → X ≠ ∅ := fun X he => Option.some.inj he ▸ hn
    constructor
    · have hh := hL C hC hind B hB hY true (some T) hT
      simp only [physicalHalf,physicalInterval,fixInc,fixPrice,hN,hD,blockMap,fixedIntervalFactor,hRI,Option.map_some,
        ↓reduceIte,intervalPrice] at hh ⊢
      unfold ProductEnergyAt at hh ⊢
      convert hh using 1
    · have hh := hL C hC hind B hB hY false (some T) hT
      simp only [physicalHalf,physicalInterval,fixInc,fixPrice,hN,hD,blockMap,fixedIntervalFactor,hRI,Option.map_some,
        Bool.false_eq_true,↓reduceIte,intervalPrice] at hh ⊢
      unfold ProductEnergyAt at hh ⊢
      convert hh using 1
  · constructor
    · simpa only [physicalHalf,physicalInterval,matchL,matchR,priceL,priceR,hD,Option.map_none,
        ↓reduceIte,intervalPrice] using hL C hC hind B hB hY true none (by simp)
    · simpa only [physicalHalf,physicalInterval,matchL,matchR,priceL,priceR,hD,Option.map_none,
        Bool.false_eq_true,↓reduceIte,intervalPrice] using hL C hC hind B hB hY false none (by simp)

set_option maxRecDepth 4096 in
/-- Add the nonempty residual selections to the corresponding paid product.
The same identity covers the positive background and the original signed Gram. -/
theorem productEnergies_of_split (signed : Bool) (paid : PaidProductEnergies H signed)
    (h : ProductEnergyRemainder H signed) :
    let F := withAtomPrices (physical H (summability H)) (atomPrices H (summability H))
    F.FixedProductEnergies ∧ F.UniformProductEnergies := by
  classical
  intro F
  obtain ⟨z,hz,hzt,c,hc,hu⟩ := h
  obtain ⟨c₀,hc₀,hp⟩ := paid
  let s := scaleU blockScale M₀ Qc stageTau
  let z' := fun L => (productionData H).B*s L+z L
  have hz' L : 0 ≤ z' L := add_nonneg (mul_nonneg (TheoremCBlock.Structured.B_nonneg D)
    (scaleU_nonneg' _ _ _ _)) (hz L)
  have ht : Tendsto z' atTop (𝓝 0) := by
    have hs : Tendsto s atTop (𝓝 0) := tendsto_scaleU_stage (by decide)
    simpa only [mul_zero,add_zero] using (hs.const_mul (productionData H).B).add hzt
  have Hprod : Param.AtCounterexamples params (productionData H).Y (fun L B => ∀ (left : Bool)
      (active : Option (Finset Chamber)), (∀ X, active = some X → X ≠ ∅) →
      let i := physicalInterval left active
      ProductEnergyAt physicalQueryLaw PI ((productionData H).GB.N L) (intervalIncrement H left i L)
        (physicalHalf H L B left active) (intervalIncrementPrice H left i L) (intervalPrice i)
        ((productionData H).B+z' L) ((productionData H).Y L B) (remainder (c₀+c) L B)) := by
    filter_upwards [hp,hu] with L hL hL'
    intro C hC hind B hB hY left active hactive i
    let Z (j : Chamber → QueryDepth paperPr paperH) (ω : PhysicalQueryIndices) := physicalHalf H L B left active j ω
    have hgood := hL C hC hind B hB hY left active
    have hbad := hL' C hC hind B hB hY left active hactive
    let g j ω := reservedCut.form (tensorLaw (paidAtom H signed left i L)) (Z j ω) (Z j ω)
    let r j ω := nonemptyForm (paidAtom H signed left i L) (residualAtom H signed left i L) (Z j ω)
    have he j ω : reservedCut.form (tensorLaw fun b => (productionData H).GB.N L b+
        intervalIncrement H left i L b) (Z j ω) (Z j ω) = g j ω+r j ω := by
      simp_rw [atom_split_at H signed]; exact form_split_nonempty _ _ _
    let err := (L:ℝ)^(-cancellationDecay)*density (blockScale*L) B
    let P := ∏ b,(1+intervalIncrementPrice H left i L b)
    let P₀ := sitePrice H fullMomentSites left i L
    let Y := (productionData H).Y L B
    let M := intervalPrice i
    change physicalQueryLaw.expect (fun j => (PI).expect fun ω =>
      reservedCut.form (tensorLaw fun b => (productionData H).GB.N L b+intervalIncrement H left i L b)
        (Z j ω) (Z j ω)) ≤ _
    have hadd := physicalQueryLaw.expect_congr fun j =>
      ((PI).expect_congr (he j)).trans ((PI).expect_add (g j) (r j))
    rw [hadd,FiniteLaw.expect_add]
    have ha : physicalQueryLaw.expect (fun j => (PI).expect (g j)) ≤
        (backgroundPrice H signed*(1+s L))*M*Y*P₀+c₀*err := by
      dsimp only [err]; rw [←mul_assoc c₀]; exact hgood
    have hb : physicalQueryLaw.expect (fun j => (PI).expect (r j)) ≤
        ((1+s L)*((productionData H).B*P-backgroundPrice H signed*P₀)+z L*P)*M*Y+c*err := by
      dsimp only [err]; rw [←mul_assoc c]; exact hbad
    change _ ≤ ((productionData H).B+z' L)*M*Y*P+((c₀+c)*(L:ℝ)^(-cancellationDecay))*density (blockScale*L) B
    rw [mul_assoc (c₀+c)]
    exact split_price ha hb
  exact productEnergies_of_intervals U S H z' hz' ht (c₀+c) (add_nonneg hc₀ hc) Hprod

/-- Unit mixed moments on every actual physical increment suffice for all four
energy inequalities, with the full signed Gram and the published prices. -/
theorem productEnergies_of_unit_sites (h : UnitChangeSites H (fun _ _ => True)) :
    let F := withAtomPrices (physical H (summability H)) (atomPrices H (summability H))
    F.FixedProductEnergies ∧ F.UniformProductEnergies := by
  obtain ⟨c,hc,hp⟩ := production_signed_products_on H (fun _ _ => True) h
  let s := scaleU blockScale M₀ Qc stageTau
  let z := fun L => (productionData H).B*s L
  have hz L : 0 ≤ z L := mul_nonneg (TheoremCBlock.Structured.B_nonneg D) (scaleU_nonneg' _ _ _ _)
  have ht : Tendsto z atTop (𝓝 0) := by
    have hs : Tendsto s atTop (𝓝 0) := tendsto_scaleU_stage (by decide)
    simpa only [mul_zero] using hs.const_mul (productionData H).B
  apply productEnergies_of_intervals U S H z hz ht c hc
  filter_upwards [hp] with L hL
  intro C hC hind B hB hY left active _
  have hh := hL C hC hind B hB hY left active
  have hb : (productionData H).B + z L = (productionData H).B*(1+s L) := by
    dsimp only [z]; ring
  simpa only [ite_true,hb,remainder,s] using hh

/-- The positive Gram estimate pays for all verified increments. -/
theorem productEnergies_of_uncovered (h : UncoveredProductEnergies H) :
    let F := withAtomPrices (physical H (summability H)) (atomPrices H (summability H))
    F.FixedProductEnergies ∧ F.UniformProductEnergies :=
  productEnergies_of_split U S H false
    (production_selected_gram_products (hMR := hMR) (hFour := hFour) U S H) h

/-- The exact block-restricted refinement constructed by the closing endpoint. -/
theorem productEnergies_at_block_refinement {G : Refinement
    (U.toPrefix (hMR := hMR) (hFour := hFour) ChosenMiddle.prices).toFamily}
    (hG : G = refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) ChosenMiddle.prices)
      (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U S))
    (H₀ : ComplementBounds (prefixOnly G) d) (h : UncoveredProductEnergies H₀) :
    let F := withAtomPrices (physical H₀ (summability H₀)) (atomPrices H₀ (summability H₀))
    F.FixedProductEnergies ∧ F.UniformProductEnergies := by
  subst G
  exact productEnergies_of_uncovered U S H₀ h

/-- All signed first-stage corrections are paid for on the physical family.
The remaining terms each select at least one small square-clique increment. -/
theorem productEnergies_of_smallClique {G : Refinement
    (U.toPrefix (hMR := hMR) (hFour := hFour) ChosenMiddle.prices).toFamily}
    (hG : G = refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) ChosenMiddle.prices)
      (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U S))
    (H₀ : ComplementBounds (prefixOnly G) d) (h : SmallCliqueProductEnergies H₀) :
    let F := withAtomPrices (physical H₀ (summability H₀)) (atomPrices H₀ (summability H₀))
    F.FixedProductEnergies ∧ F.UniformProductEnergies := by
  subst G
  exact productEnergies_of_split U S H₀ true
    (production_selected_signed_products (hMR := hMR) (hFour := hFour) U S H₀) h

end Sarkozy.RecordInduction.Selected.Repair
