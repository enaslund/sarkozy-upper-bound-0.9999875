module

public import Supplement.PhysicalProductionSharpAssembly

/-! Both interval products of the actual signed Gram family after summing every original
sharp-first term. The only unselected increments are at the initial square-clique primes. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.Structured Sarkozy.TheoremC Sarkozy.BracketEnergy
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.PaperFrame Sarkozy.FourierArithmetic
  Sarkozy.Functional Sarkozy.DensityChain Sarkozy.DensityChain2 Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper
  Sarkozy.RecordExpansion Sarkozy.IndexSupport Sarkozy.Comparison Sarkozy.DensityFibre Sarkozy.RecordInduction.Production

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "D" => productionData H
local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP
local notation "PI" => FiniteLaw.uniform PhysicalQueryIndices

theorem interval_sharp_price (L : ℕ) (left : Bool) (i : IntervalChoice)
    (f : ScaleAtom L → Bool) (σ : ∀ b, Option ((productionData H).FS.Ib L b)) (t : (productionData H).FS.Tag)
    (φ : ∀ b, HPiece D L b) (hφ : ∀ b, hpieceCoef D L f σ t b (φ b) ≠ 0) :
    (∏ b, hpieceW D L (intervalIncrement H left i L) b (φ b)) * ((stepR (mods L) (hTermAtoms D L φ) 1 : ℕ):ℝ)^decay ≤
      (∏ b, hpieceG D L b (φ b)) * ∏ b, (if f b then intervalIncrementPrice H left i L b else 1) := by
  have ha : 0 ≤ decay := by norm_num [decay]
  have hs := hselF_of_parity D (prefix_pairwise (paper_pairwise L))
    (parity_blockPaperStandingAt _ decay ha recordIndex) (hsel_blockPaperStandingAt _ decay ha recordIndex) L
  apply sharp_selected_price D L _ (fun b => (intervalIncrement_positive H left i L b).1) f σ t φ hφ
    (crtModuli_pairwise blocks (paper_pairwise L)) _ hs
  intro b
  rw [← sum_abs_lawDensity_eq_mass _ (intervalIncrement_positive H left i L b).1]
  cases i with
  | some p => exact wrapInc_price_le D L b (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hs b)
  | none =>
    cases left
    · exact envIncR_price_le D L b (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hs b)
    · exact envIncL_price_le D L b (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hs b)

/-- The square-conductor price of the whole physical interval increment. -/
theorem interval_record_conductor_price (left : Bool) (i : IntervalChoice) (L : ℕ) (b : ScaleAtom L) :
    mass (intervalIncrement H left i L b)*((leastSquare (mods L b):ℕ):ℝ)^decay ≤
      intervalIncrementPrice H left i L b := by
  have ha : 0 ≤ decay := by norm_num [decay]
  have hs := hselF_of_parity D (prefix_pairwise (paper_pairwise L))
    (parity_blockPaperStandingAt _ decay ha recordIndex) (hsel_blockPaperStandingAt _ decay ha recordIndex) L
  rw [←sum_abs_lawDensity_eq_mass _ (intervalIncrement_positive H left i L b).1]
  cases i with
  | some _ => exact wrapInc_price_le D L b (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hs b)
  | none =>
    cases left
    · exact envIncR_price_le D L b (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hs b)
    · exact envIncL_price_le D L b (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hs b)

/-- Both averaged quadratic energies on a mask of physical increments, using the actual signed Gram family. -/
def SignedProductsOn (P : ∀ L, ScaleAtom L → Prop) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
    ∀ (left : Bool) (active : Option (Finset Chamber)),
    let i := physicalInterval left active
    ProductEnergyAt physicalQueryLaw (PI) ((productionData H).GB.N L)
      (fun b => open Classical in if P L b then intervalIncrement H left i L b else 0)
      (physicalHalf H L B left active)
      (fun b => open Classical in if P L b then intervalIncrementPrice H left i L b else 0)
      (intervalPrice i) ((productionData H).B * (1+scaleU blockScale M₀ Qc stageTau L))
      ((productionData H).Y L B) (c*(L:ℝ)^(-cancellationDecay)*density (blockScale*L) B))

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
set_option linter.constructorNameAsVariable false in
/-- Two-sided first-stage replacement for a physical spectator family, at its own
square-conductor prices. Both the lifted test and the spectators may be chosen independently. -/
theorem production_gram_subfamilies_on (P : ∀ L, ScaleAtom L → Prop) :
    ∃ c : ℝ, 0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (left : Bool) (active : Option (Finset Chamber))
        (Q : ∀ b,TheoremCBlock.AtomMeasure paperM0 blocks paperTail L b) (p : ScaleAtom L → ℝ),
      (∀ b,IsPositiveRecord (Q b)) → (∀ b,mass (Q b) ≤ LargeSums.incPrice D L b) →
      (∀ b,P L b → RecordMoment (Q b) params.densityExponent) → (∀ b,0 ≤ p b) →
      (∀ b,mass (Q b)*((leastSquare (mods L b):ℕ):ℝ)^decay ≤ p b) →
      let Z := averagedCut physicalQueryLaw (PI) (physicalHalf H L B left active)
      let maskQ := fun b => open Classical in if P L b then Q b else 0
      |Z (tensorLaw fun b => (productionData H).GB.N L b + maskQ b) -
        Z (tensorLaw fun b => (productionData H).GB.N₀ L b + maskQ b)| ≤
        (((1+scaleU blockScale M₀ Qc stageTau L)*(productionData H).Y L B)*
          intervalPrice (physicalInterval left active)*(productionData H).GB.Rerr) *
          (∏ b, (1 + open Classical in if P L b then p b else 0)) +
          c*(L:ℝ)^(-cancellationDecay)*density (blockScale*L) B ∧
      (∀ (f : ScaleAtom L → Bool), (∀ b,f b=true → P L b) →
        |Z (tensorLaw fun b => if f b then Q b else (productionData H).GB.N L b) -
          Z (tensorLaw fun b => if f b then Q b else (productionData H).GB.N₀ L b)| ≤
          (((1+scaleU blockScale M₀ Qc stageTau L)*(productionData H).Y L B)*
            intervalPrice (physicalInterval left active)*(∏ b,if f b then p b else 1))*(productionData H).GB.Rerr +
            c*(L:ℝ)^(-cancellationDecay)*density (blockScale*L) B) ∧
      (∀ (S : Finset (ScaleAtom L → Bool)),(∀ f∈S,∀ b,f b=true → P L b) →
        (∑ f∈S,|Z (tensorLaw fun b => if f b then Q b else (productionData H).GB.N L b) -
          Z (tensorLaw fun b => if f b then Q b else (productionData H).GB.N₀ L b)|) ≤
          ((((1+scaleU blockScale M₀ Qc stageTau L)*(productionData H).Y L B)*intervalPrice (physicalInterval left active))*
            (∑ f∈S,∏ b,if f b then p b else 1))*(productionData H).GB.Rerr +
            c*(L:ℝ)^(-cancellationDecay)*density (blockScale*L) B) ∧
      ∀ (S : Finset (ScaleAtom L → Bool)),(∀ f∈S,∀ b,f b=true → P L b) →
        (∀ f∈S,∃ b,f b=true) → (productionData H).FS.Tag →
        (∑f∈S,|Z (tensorLaw fun b=>if f b then Q b else (productionData H).GB.N₀ L b)|) ≤
          (((1+scaleU blockScale M₀ Qc stageTau L)*(productionData H).Y L B)*intervalPrice (physicalInterval left active))*
            (∑f∈S,∏b,if f b then p b else 1+(productionData H).GB.uprice L b)+
            c*(L:ℝ)^(-cancellationDecay)*density (blockScale*L) B) := by
  classical
  obtain ⟨c₁,hc₁,hsmall⟩ := production_small_sharp_record_terms H
  obtain ⟨c₂,hc₂,hlarge⟩ := production_sharp_large_record_energies H
  let n := (Fintype.card (productionData H).FS.Tag : ℝ)
  let X := Real.exp (2*(productionData H).SM.bound)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hX : 0 ≤ X := Real.exp_nonneg _
  refine ⟨n*(c₂+c₁*X),mul_nonneg hn (add_nonneg hc₂ (mul_nonneg hc₁ hX)),?_⟩
  filter_upwards [hsmall,hlarge,eventually_ge_atTop 1] with L hs hl hL
  intro C hC hind B hB hY left active Q p hQ hraw hmoment hp hprice
  let i := physicalInterval left active
  let u := physicalEmbedding H left
  let Z := physicalHalf H L B left active
  let F := averagedCut physicalQueryLaw (PI) Z
  let weight (f : ScaleAtom L → Bool) := ∏ b, if f b then p b else 1
  let E := fun φ : (∀ b, HPiece D L b) => hTermAtoms D L φ
  let K := fun (φ : ∀ b, HPiece D L b) b => hpieceK D L Q b (φ b)
  let V := fun φ => selectionVariation L (E φ) (K φ)
  let en := fun φ => physicalQueryLaw.expect (fun j => (PI).expect (productionEnergy H L B (K φ) u i j))
  let T := ((blockScale*L:ℕ):ℝ)^stageTau
  let big := univ.filter (fun φ => T < sharpConductor H L φ)
  let α := density (blockScale*L) B
  let δ := (L:ℝ)^(-cancellationDecay)
  let r := c₁*(L:ℝ)^(-(1/250:ℝ))*α
  let base := (1+scaleU blockScale M₀ Qc stageTau L)*(productionData H).Y L B
  let amp := base*intervalPrice i
  let ns := univ.filter (fun σ : (∀ b, Option ((productionData H).FS.Ib L b)) => σ ≠ fun _ => none)
  let wt := fun f σ (t : (productionData H).FS.Tag) => sharpCoefficient D L t f σ
  let bigSum := fun f σ t => ∑ φ ∈ big, wt f σ t φ * en φ
  let varSum := fun f σ t => ∑ φ, wt f σ t φ * V φ
  let rem := fun f σ => ∑ t, (bigSum f σ t + r*varSum f σ t)
  have hw (f σ t φ) : 0 ≤ wt f σ t φ := prod_nonneg fun b _ => abs_nonneg _
  have hα : 0 ≤ α := density_nonneg _ _
  have hV (φ) : 0 ≤ V φ := prod_nonneg fun b _ => sum_nonneg fun _ _ => abs_nonneg _
  have hen (φ) : 0 ≤ en φ := physicalQueryLaw.expect_nonneg fun _ => (PI).expect_nonneg fun _ => abs_nonneg _
  have hbig (f σ t) : 0 ≤ bigSum f σ t := sum_nonneg fun φ _ => mul_nonneg (hw ..) (hen φ)
  have hvar (f σ t) : 0 ≤ varSum f σ t := sum_nonneg fun φ _ => mul_nonneg (hw ..) (hV φ)
  have hr : 0 ≤ r := mul_nonneg (mul_nonneg hc₁ (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hα
  have hbase : 0 ≤ base := mul_nonneg (by linarith [scaleU_nonneg blockScale M₀ Qc stageTau L]) (Param.counterexample_pos params hC hY).le
  have hamp : 0 ≤ amp := mul_nonneg hbase (intervalPrice_pos H i)
  have hweight (f) : 0 ≤ weight f := prod_nonneg fun b _ => by
    split_ifs
    · exact hp b
    · exact zero_le_one
  have hinj : Injective u := by
    cases left
    · exact (productionData H).S.Q.hw
    · exact (productionData H).S.Q.hu
  have hfen (φ) : |F (tensorLaw (K φ))| ≤ en φ := by
    refine (averagedCut_abs_le physicalQueryLaw (PI) Z _).trans_eq (physicalQueryLaw.expect_congr fun j =>
      (PI).expect_congr fun ω => physicalHalf_energy H L B left active (K φ) j ω)
  have piece (f : ScaleAtom L → Bool) (hmask : ∀b,f b=true → P L b) (σ : ∀b,Option ((D).FS.Ib L b))
      (t : (D).FS.Tag) (hn : ∀φ,(∀b,hpieceCoef D L f σ t b (φ b)≠0) → (hTermAtoms D L φ).Nonempty) :
      |F (tensorLaw (sharpPiece D L Q f σ))| ≤ (amp*weight f)*
        tagWeight ((D).FS.tag L) ((D).FS.dprice L) ((D).FS.vprice L) (fun b=>if f b then 0 else (D).GB.uprice L b) t σ+
        rem f σ := by
    let e := fun φ => (if φ ∈ big then en φ else 0) + r*V φ
    have hterm (φ : ∀ b, HPiece D L b) (hφ : ∀ b, hpieceCoef D L f σ t b (φ b) ≠ 0) :
        |F (tensorLaw (K φ))| ≤ (∏ b, hpieceG D L b (φ b)) * (amp*weight f) + e φ := by
      have hg₀ : 0 ≤ ∏ b, hpieceG D L b (φ b) := prod_nonneg fun b _ => hpieceG_nonneg D L b _
      by_cases hb : φ ∈ big
      · have h₀ := mul_nonneg hg₀ (mul_nonneg hamp (hweight f))
        have h₁ := mul_nonneg hr (hV φ)
        rw [show e φ = en φ + r*V φ by simp [e,hb]]
        linarith only [hfen φ,h₀,h₁]
      · have hT : sharpConductor H L φ ≤ T := scale_le_of_filter (sharpConductor H L) hb
        have h := hs C hC hind B hB hY i u hinj Q hQ f σ t φ (fun b hb => hmoment b (hmask b hb)) hφ (hn φ hφ)
          ((sharpConductor_eq H L φ) ▸ hT)
        have ha : 0 ≤ decay := by norm_num [decay]
        have hsel := hselF_of_parity D (prefix_pairwise (paper_pairwise L))
          (parity_blockPaperStandingAt _ decay ha recordIndex) (hsel_blockPaperStandingAt _ decay ha recordIndex) L
        have hpr := mul_le_mul_of_nonneg_right (sharp_selected_price D L Q (fun b => (hQ b).1)
          f σ t φ hφ (crtModuli_pairwise blocks (paper_pairwise L)) p hsel hprice) hamp
        dsimp only [e]
        rw [ite_eq_right hb,zero_add]
        refine (hfen φ).trans (h.trans ?_)
        dsimp only [r,amp,base,weight,α,V,E,K] at hpr ⊢
        linarith only [hpr]
    refine (sharp_piece_choice_price D L Q F f σ t (mul_nonneg hamp (hweight f)) e hterm).trans
      (add_le_add (le_refl _) ?_)
    have he := sum_sharp_rem big (wt f σ t) en V r
    exact he.le.trans (single_le_sum (fun t _ => add_nonneg (hbig f σ t) (mul_nonneg hr (hvar f σ t))) (mem_univ t))
  have hdiff (f : ScaleAtom L → Bool) (hmask : ∀ b, f b = true → P L b) :
      |F (tensorLaw (fun b => if f b then Q b else (productionData H).GB.N L b)) -
        F (tensorLaw (fun b => if f b then Q b else (productionData H).GB.N₀ L b))| ≤
        (amp*weight f)*(productionData H).GB.Rerr + ∑ σ ∈ ns, rem f σ := by
    apply sharp_abs_difference_price D L Q F f (mul_nonneg hamp (hweight f))
    intro σ hσ t
    exact piece f hmask σ t (sharp_choice_nonempty D L f σ hσ t)
  have bound (T : Finset (ScaleAtom L → Bool)) (ss : Finset (∀b,Option ((D).FS.Ib L b))) :
      (∑ f ∈ T, ∑ σ ∈ ss,rem f σ) ≤ n*(c₂*δ*α+r*X) :=
    sum_sharp_remainders T ss bigSum varSum hbig hvar hr
      (fun t => hl B i Q hQ hraw u t) (fun t => production_sharp_record_error_sum H L Q hQ hraw t)
  have hrem := bound (siteChoices P L) ns
  have hdec : (L:ℝ)^(-(1/250:ℝ)) ≤ δ := Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hL) (by norm_num [cancellationDecay])
  have hrx : r*X ≤ (c₁*X)*δ*α := by
    have hε := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdec (mul_nonneg hc₁ hX)) hα
    dsimp only [r]
    linarith only [hε]
  have he₁ : n*(c₂*δ*α + r*X) ≤ n*(c₂+c₁*X)*δ*α := by
    exact (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hrx) hn).trans_eq (by ring)
  let maskQ := fun b => if P L b then Q b else 0
  let P₀ := ∏ b,(1+if P L b then p b else 0)
  have hd : |F (tensorLaw (fun b => (productionData H).GB.N L b + maskQ b)) -
      F (tensorLaw (fun b => (productionData H).GB.N₀ L b + maskQ b))| ≤
      (amp*(productionData H).GB.Rerr)*P₀ + n*(c₂+c₁*X)*δ*α := by
    rw [masked_tensor_sum (P L) F _ Q,masked_tensor_sum (P L) F _ Q,← sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun f hf => hdiff f (mem_filter.mp hf).2)).trans ?_)
    rw [sum_add_distrib]
    refine add_le_add (le_of_eq ?_) (hrem.trans he₁)
    have hP₀ : (∑ f ∈ siteChoices P L, weight f) = P₀ := filter_product (P L) p
    rw [← sum_mul,← mul_sum]
    exact (congrArg (fun x => (amp*x)*(productionData H).GB.Rerr) hP₀).trans (by ring)
  refine ⟨hd,?_,?_,?_⟩
  · intro f hf
    have one := bound {f} ns
    rw [sum_singleton] at one
    exact (hdiff f hf).trans (add_le_add le_rfl (one.trans he₁))
  · intro S hS
    refine (sum_le_sum (fun f hf => hdiff f (hS f hf))).trans ?_
    rw [sum_add_distrib,←sum_mul,←mul_sum]
    exact add_le_add le_rfl ((bound S ns).trans he₁)
  · intro S hf active t
    let zero : ∀b,Option ((D).FS.Ib L b) := fun _=>none
    let w := fun f : ScaleAtom L → Bool => ∏b,if f b then p b else 1+(D).GB.uprice L b
    have each (f) (mem : f∈S) : |F (tensorLaw (fun b=>if f b then Q b else (D).GB.N₀ L b))| ≤ amp*w f+rem f zero := by
      have h := piece f (hf f mem) zero t (fun φ hφ => by
        obtain ⟨b,yes⟩ := active f mem
        refine ⟨b,?_⟩
        by_contra no
        have all := hφ b
        rw [eq_mu_of_not_mem_hTermAtoms D L φ b no] at all
        simp only [hpieceCoef,yes,Bool.true_eq_false,and_false,ite_false,ne_self_iff_false] at all)
      have eq : weight f*tagWeight ((D).FS.tag L) ((D).FS.dprice L) ((D).FS.vprice L)
          (fun b=>if f b then 0 else (D).GB.uprice L b) t zero=w f := by
        unfold weight tagWeight w
        rw [←prod_mul_distrib]
        exact prod_congr rfl fun b _=>by cases he : f b <;> simp only [zero,he,Option.elim_none,Bool.false_eq_true,ite_false,ite_true,add_zero,mul_one,one_mul]
      rw [mul_assoc,eq] at h
      exact h
    have remBound := bound S {zero}
    rw [show (∑f∈S,∑σ∈({zero} : Finset (∀b,Option ((D).FS.Ib L b))),rem f σ)=∑f∈S,rem f zero from
      sum_congr rfl (fun f _=>sum_singleton _ _)] at remBound
    refine (sum_le_sum each).trans ?_
    rw [sum_add_distrib,←mul_sum]
    exact add_le_add le_rfl (remBound.trans he₁)

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
set_option linter.constructorNameAsVariable false in
/-- Uniform absolute Gram errors on any chosen support family. -/
theorem production_gram_error_subfamilies_on (P : ∀ L, ScaleAtom L → Prop) :
    ∃ c : ℝ, 0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (left : Bool) (active : Option (Finset Chamber))
        (Q : ∀ b,TheoremCBlock.AtomMeasure paperM0 blocks paperTail L b) (p : ScaleAtom L → ℝ),
      (∀ b,IsPositiveRecord (Q b)) → (∀ b,mass (Q b) ≤ LargeSums.incPrice D L b) →
      (∀ b,P L b → RecordMoment (Q b) params.densityExponent) → (∀ b,0 ≤ p b) →
      (∀ b,mass (Q b)*((leastSquare (mods L b):ℕ):ℝ)^decay ≤ p b) →
      let Z := averagedCut physicalQueryLaw (PI) (physicalHalf H L B left active)
      let maskQ := fun b => open Classical in if P L b then Q b else 0
      |Z (tensorLaw fun b => (productionData H).GB.N L b + maskQ b) -
        Z (tensorLaw fun b => (productionData H).GB.N₀ L b + maskQ b)| ≤
        (((1+scaleU blockScale M₀ Qc stageTau L)*(productionData H).Y L B)*
          intervalPrice (physicalInterval left active)*(productionData H).GB.Rerr) *
          (∏ b, (1 + open Classical in if P L b then p b else 0)) +
          c*(L:ℝ)^(-cancellationDecay)*density (blockScale*L) B ∧
      (∀ (f : ScaleAtom L → Bool), (∀ b,f b=true → P L b) →
        |Z (tensorLaw fun b => if f b then Q b else (productionData H).GB.N L b) -
          Z (tensorLaw fun b => if f b then Q b else (productionData H).GB.N₀ L b)| ≤
          (((1+scaleU blockScale M₀ Qc stageTau L)*(productionData H).Y L B)*
            intervalPrice (physicalInterval left active)*(∏ b,if f b then p b else 1))*(productionData H).GB.Rerr +
            c*(L:ℝ)^(-cancellationDecay)*density (blockScale*L) B) ∧
      ∀ (S : Finset (ScaleAtom L → Bool)),(∀ f∈S,∀ b,f b=true → P L b) →
        (∑ f∈S,|Z (tensorLaw fun b => if f b then Q b else (productionData H).GB.N L b) -
          Z (tensorLaw fun b => if f b then Q b else (productionData H).GB.N₀ L b)|) ≤
          ((((1+scaleU blockScale M₀ Qc stageTau L)*(productionData H).Y L B)*intervalPrice (physicalInterval left active))*
            (∑ f∈S,∏ b,if f b then p b else 1))*(productionData H).GB.Rerr +
            c*(L:ℝ)^(-cancellationDecay)*density (blockScale*L) B) := by
  obtain ⟨c,hc,all⟩ := production_gram_subfamilies_on H P
  refine ⟨c,hc,?_⟩
  filter_upwards [all] with L hL
  intro C hC hi B hB hY left active Q p hQ hraw hm hp hprice
  have h := hL C hC hi B hB hY left active Q p hQ hraw hm hp hprice
  exact ⟨h.1,h.2.1,h.2.2.1⟩


set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
set_option linter.constructorNameAsVariable false in
/-- The whole signed Gram replacement and each individual selection. -/
theorem production_gram_error_selections_on (P : ∀ L, ScaleAtom L → Prop) :
    ∃ c : ℝ, 0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (left : Bool) (active : Option (Finset Chamber))
        (Q : ∀ b,TheoremCBlock.AtomMeasure paperM0 blocks paperTail L b) (p : ScaleAtom L → ℝ),
      (∀ b,IsPositiveRecord (Q b)) → (∀ b,mass (Q b) ≤ LargeSums.incPrice D L b) →
      (∀ b,P L b → RecordMoment (Q b) params.densityExponent) → (∀ b,0 ≤ p b) →
      (∀ b,mass (Q b)*((leastSquare (mods L b):ℕ):ℝ)^decay ≤ p b) →
      let Z := averagedCut physicalQueryLaw (PI) (physicalHalf H L B left active)
      let maskQ := fun b => open Classical in if P L b then Q b else 0
      |Z (tensorLaw fun b => (productionData H).GB.N L b + maskQ b) -
        Z (tensorLaw fun b => (productionData H).GB.N₀ L b + maskQ b)| ≤
        (((1+scaleU blockScale M₀ Qc stageTau L)*(productionData H).Y L B)*
          intervalPrice (physicalInterval left active)*(productionData H).GB.Rerr) *
          (∏ b, (1 + open Classical in if P L b then p b else 0)) +
          c*(L:ℝ)^(-cancellationDecay)*density (blockScale*L) B ∧
      ∀ (f : ScaleAtom L → Bool), (∀ b,f b=true → P L b) →
        |Z (tensorLaw fun b => if f b then Q b else (productionData H).GB.N L b) -
          Z (tensorLaw fun b => if f b then Q b else (productionData H).GB.N₀ L b)| ≤
          (((1+scaleU blockScale M₀ Qc stageTau L)*(productionData H).Y L B)*
            intervalPrice (physicalInterval left active)*(∏ b,if f b then p b else 1))*(productionData H).GB.Rerr +
            c*(L:ℝ)^(-cancellationDecay)*density (blockScale*L) B) := by
  obtain ⟨c,hc,all⟩ := production_gram_error_subfamilies_on H P
  refine ⟨c,hc,?_⟩
  filter_upwards [all] with L hL
  intro C hC hi B hB hY left active Q p hQ hraw hm hp hprice
  have h := hL C hC hi B hB hY left active Q p hQ hraw hm hp hprice
  exact ⟨h.1,h.2.1⟩

set_option linter.constructorNameAsVariable false in
/-- Two-sided first-stage replacement for a physical spectator family, at its own
square-conductor prices. Both the lifted test and the spectators may be chosen independently. -/
theorem production_gram_error_on (P : ∀ L, ScaleAtom L → Prop) :
    ∃ c : ℝ, 0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (left : Bool) (active : Option (Finset Chamber))
        (Q : ∀ b,TheoremCBlock.AtomMeasure paperM0 blocks paperTail L b) (p : ScaleAtom L → ℝ),
      (∀ b,IsPositiveRecord (Q b)) → (∀ b,mass (Q b) ≤ LargeSums.incPrice D L b) →
      (∀ b,P L b → RecordMoment (Q b) params.densityExponent) → (∀ b,0 ≤ p b) →
      (∀ b,mass (Q b)*((leastSquare (mods L b):ℕ):ℝ)^decay ≤ p b) →
      let Z := averagedCut physicalQueryLaw (PI) (physicalHalf H L B left active)
      let maskQ := fun b => open Classical in if P L b then Q b else 0
      |Z (tensorLaw fun b => (productionData H).GB.N L b + maskQ b) -
        Z (tensorLaw fun b => (productionData H).GB.N₀ L b + maskQ b)| ≤
        (((1+scaleU blockScale M₀ Qc stageTau L)*(productionData H).Y L B)*
          intervalPrice (physicalInterval left active)*(productionData H).GB.Rerr) *
          (∏ b, (1 + open Classical in if P L b then p b else 0)) +
          c*(L:ℝ)^(-cancellationDecay)*density (blockScale*L) B) := by
  obtain ⟨c,hc,ht⟩ := production_gram_error_selections_on H P
  refine ⟨c,hc,?_⟩
  filter_upwards [ht] with L hL
  intro K hK hi B hB hY left active Q p hQ hraw hm hp hprice
  exact (hL K hK hi B hB hY left active Q p hQ hraw hm hp hprice).1

set_option linter.constructorNameAsVariable false in
theorem production_signed_products_on (P : ∀ L, ScaleAtom L → Prop) (hP : UnitChangeSites H P) :
    SignedProductsOn H P := by
  classical
  obtain ⟨c₀,hc₀,hgram⟩ := production_gram_products_on H P hP
  obtain ⟨c₁,hc₁,herr⟩ := production_gram_error_on H P
  refine ⟨c₀+c₁,add_nonneg hc₀ hc₁,?_⟩
  filter_upwards [hgram,herr] with L hg he
  intro C hC hind B hB hY left active
  let i := physicalInterval left active
  let Z := physicalHalf H L B left active
  let F := averagedCut physicalQueryLaw (PI) Z
  let Q := intervalIncrement H left i L
  let p := intervalIncrementPrice H left i L
  let maskQ := fun b => if P L b then Q b else 0
  let pm := fun b => if P L b then p b else 0
  let P₀ := sitePrice H P left i L
  let U := Real.exp (productionData H).GB.U₀
  let S := 1+scaleU blockScale M₀ Qc stageTau L
  let δ := (L:ℝ)^(-cancellationDecay)
  let α := density (blockScale*L) B
  have h := he C hC hind B hB hY left active Q p (intervalIncrement_positive H left i L)
    (intervalIncrement_raw_price H left i L) (fun b hb => recordMoment_of_variation _ (intervalIncrement_positive H left i L b).1
      _ (hP L b hb _ (intervalChange H left i L b))) (intervalIncrementPrice_nonneg H left i L)
    (interval_record_conductor_price H left i L)
  have hd : F (tensorLaw (fun b => (productionData H).GB.N L b + maskQ b)) -
      F (tensorLaw (fun b => (productionData H).GB.N₀ L b + maskQ b)) ≤
      ((S*(productionData H).Y L B)*intervalPrice i*(productionData H).GB.Rerr)*P₀ + c₁*δ*α :=
    (le_abs_self _).trans h
  have h₀ : F (tensorLaw (fun b => (productionData H).GB.N₀ L b + maskQ b)) ≤
      U*S*intervalPrice i*(productionData H).Y L B*P₀ + c₀*δ*α :=
    (productAt_averaged physicalQueryLaw (PI) ((productionData H).GB.N₀ L) maskQ Z pm
      (intervalPrice i) (U*S) ((productionData H).Y L B) (c₀*δ*α)).mp (hg C hC hind B hB hY left active)
  apply (productAt_averaged physicalQueryLaw (PI) ((productionData H).GB.N L) maskQ Z pm
    (intervalPrice i) ((productionData H).B*S) ((productionData H).Y L B) ((c₀+c₁)*δ*α)).mpr
  change F (tensorLaw (fun b => (productionData H).GB.N L b + maskQ b)) ≤
    ((productionData H).B*S)*intervalPrice i*(productionData H).Y L B*P₀ + (c₀+c₁)*δ*α
  have heB : (productionData H).B = U+(productionData H).GB.Rerr := rfl
  rw [heB]
  linarith only [hd,h₀]

/-- The full signed product for both query embeddings and both interval conventions, at the
actual twelve-query family. Only increments on square-clique primes below 2¹⁶ are omitted. -/
theorem production_selected_signed_products
    (U : UpperRecordInputs hW A) (S : MiddleSideInputs hW A ChosenMiddle.prices)
    (H' : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour)
      ChosenMiddle.prices) (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U S))) d) :
    SignedProductsOn H' fullMomentSites :=
  production_signed_products_on H' fullMomentSites (unit_full_moment_sites (hMR := hMR) (hFour := hFour) U S H')

end Sarkozy.RecordInduction.Selected.Repair
