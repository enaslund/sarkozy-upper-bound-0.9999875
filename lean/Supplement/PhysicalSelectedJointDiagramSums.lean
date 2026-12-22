module

public import Supplement.PhysicalSelectedJointMeanPhysicalResidual

/-! The common oriented-diagonal mean and its positive residual as finite
sums, with an explicit square-step price independent of the tested set. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production Sarkozy.Structured Sarkozy.Comparison
  Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.OpsVariance Sarkozy.Variance Sarkozy.Functional
  Sarkozy.DensityChain2 Sarkozy.DensityChain Sarkozy.IndexSupport Sarkozy.FirstStagePaper Sarkozy.TheoremCBlock
  Sarkozy.PartVRecords Sarkozy.Allocation Sarkozy.ClassData Sarkozy.MiddleRefinement Sarkozy.MiddleComparison
  Sarkozy.FourierArithmetic Sarkozy.EnvelopeInputs Sarkozy.BracketEnergy Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityFibre ChosenMiddle

set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option linter.constructorNameAsVariable false

local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP

abbrev PhysicalMeanWord (L : ℕ) :=
  (ScaleAtom L → Bool) × (ScaleAtom L → MeanSupport.Coarse) × (ScaleAtom L → Fin 2)

noncomputable def compatibleDiagramWords {A B C : Type} [Fintype B] [Fintype C] (S : Finset A)
    (scope : A → Prop) (fit : A → B → Prop) (valid : B → C → Prop) : Finset (A × B × C) := open Classical in
  (S ×ˢ univ).filter fun t => scope t.1 ∧ fit t.1 t.2.1 ∧ valid t.2.1 t.2.2

open Classical in
private theorem compatibleWords_sum {A B C : Type} [Fintype B] [Fintype C] (S : Finset A)
    (scope : A → Prop) (fit : A → B → Prop) (valid : B → C → Prop) (F : A × B × C → ℝ) :
    (∑ t∈compatibleDiagramWords S scope fit valid,F t)=∑ a∈S,if scope a then
      ∑ b∈univ.filter (fit a),∑ c∈univ.filter (valid b),F (a,b,c) else 0 := by
  rw [compatibleDiagramWords,sum_filter,sum_product]
  simp only [Fintype.sum_prod_type,sum_filter]
  apply sum_congr rfl
  intro a _
  by_cases h : scope a
  · simp only [h,true_and,ite_true]
    apply sum_congr rfl
    intro b _
    by_cases hb : fit a b
    · simp only [hb,true_and,ite_true]
    · simp only [hb,false_and,ite_false,sum_const_zero]
  · simp only [h,false_and,ite_false,sum_const_zero]

noncomputable def physicalMeanWords (L : ℕ) : Finset (PhysicalMeanWord L) :=
  compatibleDiagramWords (multiSiteSupports (ScaleAtom L)) CommonMiddleMask MeanSupport.Fits MeanOrientationFits

private theorem compat_mem {A B C : Type} [Fintype B] [Fintype C] (S : Finset A)
    (scope : A → Prop) (fit : A → B → Prop) (valid : B → C → Prop) :
    ∀ t∈compatibleDiagramWords S scope fit valid,scope t.1 ∧ fit t.1 t.2.1 ∧ valid t.2.1 t.2.2 := by
  classical
  intro t ht
  unfold compatibleDiagramWords at ht
  exact (mem_filter.mp ht).2

theorem mem_physicalMeanWords (L : ℕ) :
    ∀ t∈physicalMeanWords L,CommonMiddleMask t.1 ∧ MeanSupport.Fits t.1 t.2.1 ∧ MeanOrientationFits t.2.1 t.2.2 :=
  compat_mem (multiSiteSupports (ScaleAtom L)) (@CommonMiddleMask L) MeanSupport.Fits MeanOrientationFits

open Classical in
theorem physicalMeanWords_sum (L : ℕ) (F : PhysicalMeanWord L → ℝ) :
    (∑ t∈physicalMeanWords L,F t)=∑ f∈multiSiteSupports (ScaleAtom L),
      if CommonMiddleMask f then ∑ σ∈compatibleMeanChoices f,∑ j∈univ.filter (MeanOrientationFits σ),F (f,σ,j) else 0 :=
  compatibleWords_sum (multiSiteSupports (ScaleAtom L)) CommonMiddleMask MeanSupport.Fits MeanOrientationFits F

attribute [local irreducible] physicalMeanWords

/-- Any upper comparison price which contains the conservative published
orientation and variance weight. Supplementary nonnegative price is allowed. -/
structure PhysicalComparisonRates (w : Target.Weil) where
  rate : ∀ L,PhysicalMeanWord L → ℝ
  reserve : ∀ L,∀ t∈physicalMeanWords L,commonComparisonRate w t.2.1 t.2.2 ≤ rate L t

noncomputable def minimumComparisonRates (w : Target.Weil) : PhysicalComparisonRates w :=
  ⟨fun _ t => commonComparisonRate w t.2.1 t.2.2,fun _ _ _ => le_rfl⟩

noncomputable def physicalResidualRate {w : Target.Weil} (P : PhysicalComparisonRates w) (L : ℕ) (t : PhysicalMeanWord L) :=
  63*P.rate L t-commonMeanRate w t.1 t.2.1

theorem physicalResidualRate_nonneg {w : Target.Weil} (P : PhysicalComparisonRates w) (L : ℕ) (t : PhysicalMeanWord L)
    (ht : t∈physicalMeanWords L) : 0 ≤ physicalResidualRate P L t := by
  have h := mem_physicalMeanWords L t ht
  exact sub_nonneg.mpr ((commonMeanRate_le_comparison w t.1 h.1 t.2.1 h.2.1 t.2.2).trans
    (mul_le_mul_of_nonneg_left (P.reserve L t ht) (by norm_num)))

noncomputable def physicalDiagramMass (w : Target.Weil) (L : ℕ) (t : PhysicalMeanWord L) :=
  ∏ a∈activeMask t.1,meanOrientationMass w t.2.1 a

noncomputable def physicalDiagramStep (L : ℕ) (t : PhysicalMeanWord L) :=
  ((stepR (mods L) (activeMask t.1) 1:ℕ):ℝ)^decay

theorem physicalDiagramMass_nonneg (w : Target.Weil) (L : ℕ) (t : PhysicalMeanWord L) : 0 ≤ physicalDiagramMass w L t := by
  apply prod_nonneg
  intro a _
  unfold meanOrientationMass
  split_ifs
  · rcases a with (q|b)|j
    · exact le_rfl
    · cases hs : blockSite b with
      | inr i => simp only [meanGenericMass,hs,le_rfl]
      | inl i =>
        have h := physical_generic_mean_moment w b i
        have e := h.1.1 (fun _ => 1) (fun _ => zero_le_one)
        rw [meanGenericMass,hs]
        exact e.trans_eq h.2.2
    · exact le_rfl
  · exact zero_le_one

theorem one_le_physicalDiagramStep (L : ℕ) (t : PhysicalMeanWord L) : 1 ≤ physicalDiagramStep L t := by
  have h : 1 ≤ stepR (mods L) (activeMask t.1) 1 := leastSquare_pos _
  exact Real.one_le_rpow (by exact_mod_cast h) (by norm_num [decay])

/-- The price of the residual contains no diagonal integral or test set. -/
noncomputable def physicalResidualPrice {w : Target.Weil} (P : PhysicalComparisonRates w) (L : ℕ) :=
  ∑ t∈physicalMeanWords L,physicalResidualRate P L t*physicalDiagramMass w L t*physicalDiagramStep L t

noncomputable def physicalResidualMass {w : Target.Weil} (P : PhysicalComparisonRates w) (L : ℕ) :=
  ∑ t∈physicalMeanWords L,physicalResidualRate P L t*physicalDiagramMass w L t

theorem physicalResidualMass_nonneg {w : Target.Weil} (P : PhysicalComparisonRates w) (L : ℕ) : 0 ≤ physicalResidualMass P L := by
  unfold physicalResidualMass
  apply sum_nonneg
  intro t ht
  exact mul_nonneg (physicalResidualRate_nonneg P L t ht) (physicalDiagramMass_nonneg w L t)

theorem physicalResidualMass_le_price {w : Target.Weil} (P : PhysicalComparisonRates w) (L : ℕ) :
    physicalResidualMass P L ≤ physicalResidualPrice P L := by
  unfold physicalResidualMass physicalResidualPrice
  apply sum_le_sum
  intro t ht
  exact le_mul_of_one_le_right (mul_nonneg (physicalResidualRate_nonneg P L t ht) (physicalDiagramMass_nonneg w L t))
    (one_le_physicalDiagramStep L t)

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A) {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

noncomputable def physicalDiagramEnergy (left : Bool) (L : ℕ) (B : Finset ℤ) (t : PhysicalMeanWord L) :=
  meanOrientedEnergy U g H left L B t.2.1 t.2.2

noncomputable def physicalGrossEnergy (P : PhysicalComparisonRates hW) (left : Bool) (L : ℕ) (B : Finset ℤ) :=
  ∑ t∈physicalMeanWords L,P.rate L t*physicalDiagramEnergy U g H left L B t

noncomputable def physicalDiagramMean (left : Bool) (L : ℕ) (B : Finset ℤ) :=
  ∑ t∈physicalMeanWords L,commonMeanRate hW t.1 t.2.1*physicalDiagramEnergy U g H left L B t

noncomputable def physicalRemainingMean (spectral left : Bool) (L : ℕ) (B : Finset ℤ) :=
  (if spectral then ∑ a,spectralMatchingSingleton U g H left L B a else ∑ a,matchingSingleton U g H left L B a)+
  ∑ f∈multiSiteSupports (ScaleAtom L),commonMeanCarry U g H left L B f

theorem physicalDiagramMean_le (spectral left : Bool) (L : ℕ) (B : Finset ℤ) :
    physicalRemainingMean U g H spectral left L B+physicalDiagramMean U g H left L B ≤ fourFamilyMeanCredit U g H spectral left L B := by
  classical
  have e : physicalDiagramMean U g H left L B=∑ f∈multiSiteSupports (ScaleAtom L),commonMeanPayment U g H left L B f := by
    rw [physicalDiagramMean,physicalMeanWords_sum]
    apply sum_congr rfl
    intro f _
    unfold commonMeanPayment
    split_ifs
    · apply sum_congr rfl
      intro σ _
      rw [commonMeanEnergy,mul_sum]
      rfl
    · rfl
  rw [physicalRemainingMean,fourFamilyMeanCredit,e,add_assoc,←sum_add_distrib]
  exact add_le_add_right (sum_le_sum fun f _ => actual_common_mean_payment U g H left L B f) _

private theorem price_sums {T : Type} (S : Finset T) (r m q Z : T → ℝ) (base err : ℝ)
    (h : ∀ t∈S,r t*Z t ≤ (r t*m t*q t)*base + (r t*m t)*err) :
    (∑ t∈S,r t*Z t) ≤ (∑ t∈S,r t*m t*q t)*base+(∑ t∈S,r t*m t)*err := by
  have e := sum_le_sum h
  rwa [sum_add_distrib,←sum_mul,←sum_mul] at e

/-- Each joint residual is nonnegative before its physical energy is bounded.
The price and the common error mass in the conclusion depend on scale alone. -/
theorem physical_diagram_residual_upper (P : PhysicalComparisonRates hW) :
    ∃ c : ℝ,0≤c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B => ∀ left,
      63*physicalGrossEnergy U g H P left L B-physicalDiagramMean U g H left L B ≤
        physicalResidualPrice P L*((1+scaleU blockScale M₀ Qc stageTau L)*(productionData H).Y L B)+
          physicalResidualMass P L*(c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B)) := by
  obtain ⟨c,hc,ht⟩ := physical_mean_oriented_upper U g H
  refine ⟨c,hc,?_⟩
  filter_upwards [ht] with L hL
  intro C hC hi B hB hY left
  let Z := physicalDiagramEnergy U g H left L B
  let base := (1+scaleU blockScale M₀ Qc stageTau L)*(productionData H).Y L B
  let err := c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B
  have word (t : PhysicalMeanWord L) (ht : t∈physicalMeanWords L) :
      physicalResidualRate P L t*Z t ≤ (physicalResidualRate P L t*physicalDiagramMass hW L t*physicalDiagramStep L t)*base+
        (physicalResidualRate P L t*physicalDiagramMass hW L t)*err := by
    have m := mem_physicalMeanWords L t ht
    have hn : (activeMask t.1).Nonempty := by
      obtain ⟨T,hT⟩ := m.1.2
      have hh := mem_powersetCard.mp hT
      exact (card_pos.mp (by omega : 0<T.card)).mono hh.1
    have h := (le_abs_self _).trans (hL C hC hi B hB hY left t.1 t.2.1 t.2.2 hn m.1.1 m.2.1 m.2.2)
    have hh := mul_le_mul_of_nonneg_left h (physicalResidualRate_nonneg P L t ht)
    change physicalResidualRate P L t*Z t ≤ physicalResidualRate P L t*
      (physicalDiagramMass hW L t*((1+scaleU blockScale M₀ Qc stageTau L)*physicalDiagramStep L t*(productionData H).Y L B+err)) at hh
    apply hh.trans_eq
    unfold base
    ring
  have h := price_sums (physicalMeanWords L) _ _ _ _ base err word
  have eq : 63*physicalGrossEnergy U g H P left L B-physicalDiagramMean U g H left L B=
      ∑ t∈physicalMeanWords L,physicalResidualRate P L t*Z t := by
    rw [physicalGrossEnergy,physicalDiagramMean,mul_sum,←sum_sub_distrib]
    exact sum_congr rfl fun t _ => by change 63*(_*Z t)-_*Z t=(63*_-_)*Z t;ring
  rw [eq]
  exact h

end Sarkozy.RecordInduction.Selected.Repair
