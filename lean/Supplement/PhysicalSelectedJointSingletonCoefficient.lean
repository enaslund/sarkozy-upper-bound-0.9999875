module

public import Supplement.PhysicalSelectedJointFixedBackground

/-! All middle matching singletons in the signed physical comparison have an
exact coefficient on the induction energy. The coefficient is common to both
sides and is defined at every scale independently of the test set. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.Structured Sarkozy.TheoremC Sarkozy.BracketEnergy
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.PaperFrame Sarkozy.FourierArithmetic
  Sarkozy.Functional Sarkozy.DensityChain Sarkozy.DensityChain2 Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper
  Sarkozy.IndexSupport Sarkozy.Comparison Sarkozy.DensityFibre Sarkozy.RecordInduction.Production
  Sarkozy.RecordExpansion Sarkozy.EnvelopesPaper ChosenMiddle
open scoped Topology

set_option synthInstance.maxSize 1024
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

local notation "mods" => crtModuli paperM0 (paperAtomMap blockMap) paperTail
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP

private theorem chiBranch_mul {y : ℝ} (hy : 0 ≤ y) (x t χ : ℝ) :
    foldChiBranch (x*y) (t*y) χ = foldChiBranch x t χ*y := by
  have hs : foldDiscriminant (x*y) (t*y) χ = foldDiscriminant x t χ*y := by
    unfold foldDiscriminant
    rw [show χ*((1+χ)*(t*y)^2-(x*y)^2) = y^2*(χ*((1+χ)*t^2-x^2)) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hy, mul_comm]
  rw [foldChiBranch,hs,foldChiBranch]
  ring

/-- The exact published §31 branch evaluated on two normalized energies. -/
noncomputable def singletonFoldRate (i : Fin 33) (x t : ℝ) : ℝ :=
  if i.val<26 then max (x/uniformPieceMaximum i) (foldChiBranch x t (uniformPieceChi i))
  else max 0 (foldChiBranch x t ((tiltedChiUnits i:ℝ)/10^13))

private theorem foldRate_mul {y : ℝ} (hy : 0 ≤ y) (i : Fin 33) (x t : ℝ) :
    singletonFoldRate i (x*y) (t*y) = singletonFoldRate i x t*y := by
  unfold singletonFoldRate
  split_ifs
  · rw [chiBranch_mul hy, show x*y/uniformPieceMaximum i=x/uniformPieceMaximum i*y by ring,
      max_mul_of_nonneg _ _ hy]
  · rw [chiBranch_mul hy,max_mul_of_nonneg _ _ hy,zero_mul]

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) (g : FoldGrams hW A) {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly (refinementOfMiddle (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
    (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)))) d)

/-- The middle-block price at dilation u of the reference energy. -/
noncomputable def singletonRateAt (u : ℝ) (L : ℕ) (b : Blk) (i : Fin 33) : ℝ :=
  let a : ScaleAtom L := .inl (.inr b)
  let hn := blockNonempty hW b
  let h := mass (nonrootMeasure i hn)
  let x := max 0 (1+h-u*h*Sarkozy.TheoremCBlock.selectionFactor decay paperTail (productionData H).S.selPre L a)
  let t := u*((stepR (mods L) {a} 1 : ℕ):ℝ)^decay
  (∑ j,matchingFoldWeight hW b i hn j)*singletonFoldRate i x t-filledMatchingCharge hW b i hn*t

/-- Physical singleton coefficient at scale L, independent of the test set. -/
noncomputable def middleSingletonRate (L : ℕ) (b : Blk) (i : Fin 33) : ℝ :=
  singletonRateAt U g H (1+scaleU blockScale M₀ Qc stageTau L) L b i

theorem spectralMatchingPrice_eq_rate (L : ℕ) (B : Finset ℤ) (b : Blk) (i : Fin 33)
    (hy : 0 ≤ (productionData H).Y L B) :
    spectralMatchingPrice U g H L B b i = middleSingletonRate U g H L b i*(productionData H).Y L B := by
  let a : ScaleAtom L := .inl (.inr b)
  let u := 1+scaleU blockScale M₀ Qc stageTau L
  let hn := blockNonempty hW b
  let h := mass (nonrootMeasure i hn)
  let x := 1+h-u*h*Sarkozy.TheoremCBlock.selectionFactor decay paperTail (productionData H).S.selPre L a
  let t := u*((stepR (mods L) {a} 1 : ℕ):ℝ)^decay
  let y := (productionData H).Y L B
  have root : rootCarryMain U H L B b i = x*y := rfl
  have orbit : foldOrbitMain U H L B b = t*y := by
    dsimp [t,u,y,a,foldOrbitMain]
    ring
  have price : spectralFoldPrice U H L B b i = singletonFoldRate i (max 0 x) t*y := by
    change singletonFoldRate i (max 0 (rootCarryMain U H L B b i)) (foldOrbitMain U H L B b) = _
    rw [root,orbit,←foldRate_mul hy,max_mul_of_nonneg _ _ hy,zero_mul]
  unfold spectralMatchingPrice
  rw [price,orbit]
  change _ = ((∑ j,matchingFoldWeight hW b i hn j)*singletonFoldRate i (max 0 x) t-filledMatchingCharge hW b i hn*t)*y
  ring

/-- Sum once over the actual middle blocks. The two sides have the same coefficient. -/
noncomputable def middleSingletonTotal (L : ℕ) : ℝ :=
  ∑ b : Blk, match blockSite b with
    | .inl i => middleSingletonRate U g H L b i
    | .inr _ => 0

/-- The fixed prefix moduli and selection factors give a finite sum indexed
by physical middle blocks. Only its real argument varies with scale. -/
noncomputable def middleSingletonAt (u : ℝ) : ℝ :=
  ∑ b : Blk, match blockSite b with
    | .inl i => singletonRateAt U g H u 0 b i
    | .inr _ => 0

theorem middleSingletonTotal_eq_at (L : ℕ) : middleSingletonTotal U g H L =
    middleSingletonAt U g H (1+scaleU blockScale M₀ Qc stageTau L) := by
  apply sum_congr rfl
  intro b _
  cases hs : blockSite b with
  | inl i =>
    simp only [middleSingletonRate,singletonRateAt,stepR,prod_singleton,one_mul]
    rfl
  | inr _ => rfl

private theorem singletonRate_continuous (b : Blk) (i : Fin 33) :
    Continuous (fun u => singletonRateAt U g H u 0 b i) := by
  unfold singletonRateAt singletonFoldRate
  split_ifs <;> unfold foldChiBranch foldDiscriminant <;> fun_prop

theorem middleSingletonTotal_tendsto :
    Tendsto (middleSingletonTotal U g H) atTop (𝓝 (middleSingletonAt U g H 1)) := by
  have h : Continuous (middleSingletonAt U g H) := by
    unfold middleSingletonAt
    apply continuous_finsetSum
    intro b _
    cases hb : blockSite b with
    | inl i => exact singletonRate_continuous U g H b i
    | inr _ => exact continuous_const
  have hu : Tendsto (fun L => 1+scaleU blockScale M₀ Qc stageTau L) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add
      (tendsto_scaleU_stage (M0:=M₀) (Qcl:=Qc) (by norm_num [blockScale] : 1≤blockScale))
  simpa only [Function.comp_def,←middleSingletonTotal_eq_at] using (h.tendsto 1).comp hu

/-- The original singleton energies at every other site and all multisite carry terms. -/
noncomputable def otherRemainingMean (left : Bool) (L : ℕ) (B : Finset ℤ) : ℝ :=
  (∑ a : ScaleAtom L, if jointSite a=some true then 0 else singletonRecovered U g H left L B a) +
    ∑ f∈multiSiteSupports (ScaleAtom L),commonMeanCarry U g H left L B f

theorem physicalRemainingMean_eq_singletons (left : Bool) (L : ℕ) (B : Finset ℤ)
    (hy : 0 ≤ (productionData H).Y L B) :
    physicalRemainingMean U g H true left L B =
      otherRemainingMean U g H left L B + middleSingletonTotal U g H L*(productionData H).Y L B := by
  let rate : ScaleAtom L → ℝ
    | .inl (.inr b) => match blockSite b with
      | .inl i => middleSingletonRate U g H L b i
      | .inr _ => 0
    | _ => 0
  have atom (a : ScaleAtom L) : spectralMatchingSingleton U g H left L B a =
      (if jointSite a=some true then 0 else singletonRecovered U g H left L B a) +
        rate a*(productionData H).Y L B := by
    rcases a with (q|b)|t
    · simp [spectralMatchingSingleton,singletonRecovered,jointSite,rate]
    · cases hs : blockSite b with
      | inl i => simpa [spectralMatchingSingleton,jointSite,hs,rate] using spectralMatchingPrice_eq_rate U g H L B b i hy
      | inr i => simp [spectralMatchingSingleton,singletonRecovered,jointSite,hs,rate]
    · simp [spectralMatchingSingleton,singletonRecovered,jointSite,rate]
  have total : ∑ a, rate a = middleSingletonTotal U g H L := by
    simp [Fintype.sum_sum_type,rate,middleSingletonTotal]
  simp only [physicalRemainingMean,ite_true,atom,sum_add_distrib,←sum_mul,total,otherRemainingMean]
  ring

/-- The signed estimate with all middle singleton prices in the coefficient on
the induction energy. The scale-independent background and free budget retain
their published values. -/
def SingletonPricedComparison (R : PhysicalComparisonRates hW) (free : ℝ) : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∃ c : ℝ, 0 ≤ c ∧
    Param.AtCounterexamples params (productionData H).Y fun L B =>
      63*singletonExteriorLoss U H L B -
        (otherRemainingMean U g H true L B + otherRemainingMean U g H false L B)/2 ≤
      63*(physicalGrossEnergy U g H R true L B + physicalGrossEnergy U g H R false L B)/2 +
        (free-retainedBackgroundPrice H 0+middleSingletonAt U g H 1+e L)*(productionData H).Y L B + remainder c L B

theorem fixedSignedComparison_iff_singletonPriced (R : PhysicalComparisonRates hW) (free : ℝ) :
    FixedSignedComparison U g H true R free ↔ SingletonPricedComparison U g H R free := by
  let change := fun L => middleSingletonTotal U g H L-middleSingletonAt U g H 1
  have hz : Tendsto change atTop (𝓝 0) := by
    simpa only [change,sub_self] using (middleSingletonTotal_tendsto U g H).sub_const (middleSingletonAt U g H 1)
  constructor
  · rintro ⟨e,he,c,hc,test⟩
    refine ⟨fun L => e L+change L, by simpa only [add_zero] using he.add hz, c,hc,?_⟩
    filter_upwards [test] with L hL
    intro C hC prev B hB hY
    have hy := (Param.counterexample_pos params hC hY).le
    have ht := hL C hC prev B hB hY
    rw [physicalRemainingMean_eq_singletons U g H true L B hy,physicalRemainingMean_eq_singletons U g H false L B hy] at ht
    dsimp only [change]
    linarith only [ht]
  · rintro ⟨e,he,c,hc,test⟩
    refine ⟨fun L => e L-change L, by simpa only [sub_zero] using he.sub hz, c,hc,?_⟩
    filter_upwards [test] with L hL
    intro C hC prev B hB hY
    have hy := (Param.counterexample_pos params hC hY).le
    have ht := hL C hC prev B hB hY
    rw [physicalRemainingMean_eq_singletons U g H true L B hy,physicalRemainingMean_eq_singletons U g H false L B hy]
    dsimp only [change]
    linarith only [ht]

end Sarkozy.RecordInduction.Selected.Repair
