module

public import Supplement.PhysicalSelectedJointVarianceExterior
public import Supplement.PhysicalSelectedJointMatchingAllocation

/-! In the actual selected allocation the independent-half variance credit
may be evaluated with the positive Gram exterior and its native selection price. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.PaperFrame Sarkozy.DensityFibre
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production
  Sarkozy.FourierArithmetic Sarkozy.Structured Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice
  Sarkozy.OpsVariance Sarkozy.Variance Sarkozy.Functional Sarkozy.DensityChain2 Sarkozy.DensityChain Sarkozy.IndexSupport
  Sarkozy.FirstStagePaper Sarkozy.MiddleRecords Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityUpgrade
  Sarkozy.TheoremCBlock Sarkozy.PartVRecords Sarkozy.EnvelopeSteps Sarkozy.ClassInputsPaper ChosenMiddle
open scoped Topology

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) {G : Refinement (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily}
  {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (I := (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily)
    (prefixOnly (I := U.toPrefix (hMR := hMR) (hFour := hFour) prices) G) d)

local notation "blocks" => paperAtomMap blockMap
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP
local notation "Fₗ" => blockLift paperM0 blocks paperTail

/-- The independent-half term has its actual positive background, less the
priced signed change. Nonnegativity permits truncation after this subtraction. -/
noncomputable def positiveVariancePrice (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L)) :=
  let D := productionData H
  let m := envM D L ω
  let γ := monomial (D.CL.πt L) ω
  let p := monomial (D.CL.π L) ω
  let bound := (((1+scaleU blockScale M₀ Qc stageTau L)*D.Y L B)*p)*D.GB.Rerr
  (γ*positiveDiagonal H L B ω + bound) - max 0 (γ*varJ0 D L B ω m-bound)

noncomputable def positiveVarianceLoss (L : ℕ) (B : Finset ℤ) :=
  open Classical in ∑ ω ∈ univ.filter (fun ω : Choice ((productionData H).CL.T L) => IsSelection ω),
    if ω ∈ oneBlockVarianceWords U H L then positiveVariancePrice U H L B ω else
      -term ((productionData H).FS.lam L) ((productionData H).CL.ζ L) (Fₗ L B) ω

private theorem price_le {v a i j k d z : ℝ} (hi : 0 ≤ i) (hd : 0 ≤ d) (hw : |i-j| ≤ k+d) (hv : |v-a|≤k+z) :
    v-i ≤ ((a+k)-max 0 (j-k))+(d+z) := by
  have hmax : max 0 (j-k) ≤ i+d := max_le (add_nonneg hi hd) (by linarith only [(abs_le.mp hw).1])
  linarith only [hmax,(abs_le.mp hv).2]

/-- Both signed variance terms of a native word are replaced before summation. -/
theorem physical_native_variance_price :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ ω : Choice ((productionData H).CL.T L),NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω →
        nativeVariancePrice U H L B ω ≤ positiveVariancePrice U H L B ω+remainder c L B) := by
  obtain ⟨c,hc,ht⟩ := physical_native_independent_exterior U H
  obtain ⟨c₂,h₂,ht₂⟩ := physical_native_diagonal_exterior U H
  refine ⟨c+c₂,add_nonneg hc h₂,?_⟩
  filter_upwards [ht,ht₂] with L hL hL₂
  intro C hC hi B hB hY ω hw
  let D := productionData H
  let m := envM D L ω
  have h0 := mul_nonneg (monomial_πt_nonneg (D:=D) L ω)
    (varJ_nonneg (D:=D) L B ω m (fun b _ x => envM_nonneg L ω b x))
  have he : 0 ≤ remainder c L B := mul_nonneg (mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ _)
  dsimp only [nativeVariancePrice,positiveVariancePrice]
  rw [mul_sub,JointClosing.remainder_add]
  exact price_le h0 he (hL C hC hi B hB hY ω hw) (hL₂ C hC hi B hB hY ω hw)

/-- The scale-independent number of assignments of tags to the fixed prefix. -/
noncomputable def prefixChoiceCount :=
  Fintype.card (Choice fun b : PaperAtom Blk => ((U.toPrefix (hMR:=hMR) (hFour:=hFour) prices).toFamily.pre b).T)

/-- Native variance words have no tail tags, so their restrictions to the prefix are injective. -/
theorem native_word_count (L : ℕ) (W : Finset (Choice ((productionData H).CL.T L)))
    (hw : ∀ ω∈W,NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω) :
    W.card ≤ prefixChoiceCount (hMR:=hMR) (hFour:=hFour) U := by
  let F := (U.toPrefix (hMR:=hMR) (hFour:=hFour) prices).toFamily
  let project (v : W) : Choice (fun b : PaperAtom Blk => (F.pre b).T) := fun b => v.val (.inl b)
  have tail (v : W) (j : PaperJt L) : v.val (.inr j)=none := by
    rcases he : v.val (.inr j) with _|⟨t,e⟩
    · rfl
    · exact False.elim ((notMem_empty _) ((hw v.val v.property) (.inr j) t e he))
  have inj : Injective project := by
    intro v w h
    apply Subtype.ext; funext b
    rcases b with b|j
    · exact congrFun h b
    · exact (tail v j).trans (tail w j).symm
  rw [←Fintype.card_coe]
  exact Fintype.card_le_of_injective project inj

private theorem filter_loss {T : Type} [DecidableEq T] (S W : Finset T) (v p r : T → ℝ) (e : ℝ) (he : 0 ≤ e)
    (q : T → Prop) (hW : ∀ t∈W,q t) (h : ∀ t,q t → v t ≤ p t+e) :
    (∑ t∈S,if t∈W then v t else r t) ≤ (∑ t∈S,if t∈W then p t else r t)+W.card*e := by
  have hs (t : T) : (if t∈W then v t else r t) ≤ (if t∈W then p t else r t)+(if t∈W then e else 0) := by
    by_cases ht : t∈W
    · simpa only [ht,ite_true] using h t (hW t ht)
    · simp only [ht,ite_false,add_zero,le_rfl]
  have subset : (S.filter (·∈W)) ⊆ W := fun _ hx => (mem_filter.mp hx).2
  have hcard : ((S.filter (·∈W)).card:ℝ) ≤ W.card := by exact_mod_cast card_le_card subset
  refine (sum_le_sum fun t (_ : t∈S) => hs t).trans ?_
  rw [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard he)

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
set_option linter.constructorNameAsVariable false in
/-- Only native selections appear in the replacement error. Their number is
bounded by the fixed finite prefix even as the number of tail atoms grows. -/
theorem varianceWordLoss_le_positive :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      varianceWordLoss U H L B (oneBlockVarianceWords U H L) ≤ positiveVarianceLoss U H L B+remainder c L B) := by
  classical
  obtain ⟨c,hc,ht⟩ := physical_native_variance_price U H
  let n := (prefixChoiceCount (hMR:=hMR) (hFour:=hFour) U:ℝ)
  refine ⟨n*c,mul_nonneg (Nat.cast_nonneg _) hc,?_⟩
  filter_upwards [ht] with L hL
  intro C hC hi B hB hY
  let D := productionData H
  let W : Finset (Choice (D.CL.T L)) := oneBlockVarianceWords U H L
  have hW : ∀ (ω : Choice (D.CL.T L)),ω∈W → NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω := (oneBlockVarianceFilter U H L).property
  let S := univ.filter (fun ω : Choice (D.CL.T L) => IsSelection ω)
  let error := remainder c L B
  have he : 0 ≤ error := mul_nonneg (mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ _)
  let raw (ω : Choice (D.CL.T L)) := -term (D.FS.lam L) (D.CL.ζ L) (Fₗ L B) ω
  have hprice := hL C hC hi B hB hY
  have hsum := filter_loss S W (nativeVariancePrice U H L B) (positiveVariancePrice U H L B) raw error he
    (NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L) hW hprice
  have hcount := native_word_count U H L W hW
  have hc' : (W.card:ℝ) ≤ n := Nat.cast_le.mpr hcount
  have hrem : (W.card:ℝ)*error ≤ remainder (n*c) L B :=
    (mul_le_mul_of_nonneg_right hc' he).trans_eq (by dsimp only [error,remainder]; ring)
  exact hsum.trans (add_le_add le_rfl hrem)

section Final

variable (g : FoldGrams hW A)
local notation "Native" => signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)
variable (K : ComplementBounds (prefixOnly (blockRefinement (refinementOfMiddle
  (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
  (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g))))) d)

/-- The remaining signed allocation after pricing the two halves of each
eligible one-block variance record with its positive Gram exterior. -/
def PositiveVarianceBlockBound (h : ℝ) : Prop :=
  let P := transferSingletonBounds U g (blockRefinement_middle Native) K
  ∃ e : ℕ → ℝ,Tendsto e atTop (𝓝 0) ∧ ∃ c : ℝ,0 ≤ c ∧
    Param.AtCounterexamples params (productionData P).Y fun L B =>
      63*positiveVarianceLoss U P L B -(matchingMeanCredit U g P true L B+matchingMeanCredit U g P false L B)/2 +
        (1+scaleU blockScale M₀ Qc stageTau L)*retainedBackgroundPrice P L*(productionData P).Y L B ≤
        (64*h+e L)*(productionData P).Y L B+remainder c L B

private theorem absorb_price {x y z t v r e : ℝ} (hxy : x ≤ y+e) (h : 63*y-z+t ≤ v+r) :
    63*x-z+t ≤ v+(r+63*e) := by linarith

theorem matchingBlockBound_of_positiveVariance {h : ℝ} (hb : PositiveVarianceBlockBound U g K h) : MatchingBlockBound U g K h := by
  let P := transferSingletonBounds U g (blockRefinement_middle Native) K
  obtain ⟨u,hu,c,hc,ht⟩ := hb
  obtain ⟨v,hv,hs⟩ := varianceWordLoss_le_positive U P
  refine ⟨u,hu,c+63*v,add_nonneg hc (mul_nonneg (by norm_num) hv),?_⟩
  filter_upwards [ht,hs] with L hL hS
  intro C hC hi B hB hY
  have he : remainder c L B+63*remainder v L B=remainder (c+63*v) L B := by unfold remainder;ring
  rw [←he]
  exact absorb_price (hS C hC hi B hB hY) (hL C hC hi B hB hY)

end Final
end Sarkozy.RecordInduction.Selected.Repair
