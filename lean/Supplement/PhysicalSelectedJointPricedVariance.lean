module

public import Supplement.PhysicalSelectedJointPositiveVariance
public import Supplement.PhysicalSelectedJointVarianceDiagonal
public import Supplement.PhysicalSelectedJointOldVariance

/-! The full scalar variance price and restored credit on native selections.
On larger native selections their signed comparison value may also be kept. -/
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

/-- The diagonal costs the full physical bracket price. Restoration with the
tag's own centered norm offsets it by the old-law credit beyond the Gram error. -/
noncomputable def pricedVarianceWord (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L)) :=
  let D := productionData H
  let x := ((1+scaleU blockScale M₀ Qc stageTau L)*D.Y L B)*monomial (D.CL.π L) ω
  x*D.B-max 0 (oldVarianceCredit U H L B ω-x*D.GB.Rerr)

/-- Full diagonal cost less a supplied independent-half credit above the Gram error. -/
noncomputable def varianceWordWithCredit (L : ℕ) (B : Finset ℤ) (ω : Choice ((productionData H).CL.T L)) (credit : ℝ) :=
  let D := productionData H
  let x := ((1+scaleU blockScale M₀ Qc stageTau L)*D.Y L B)*monomial (D.CL.π L) ω
  x*D.B-max 0 (credit-x*D.GB.Rerr)

private theorem price_monotone {v p j k o a ds dj : ℝ} (hj : 0 ≤ dj)
    (hdiag : v ≤ p+ds) (hold : o ≤ j+dj) (heq : p+k=a) :
    (v+k)-max 0 (j-k) ≤ (a-max 0 (o-k))+(ds+dj) := by
  have hmax : max 0 (o-k) ≤ max 0 (j-k)+dj := max_le (add_nonneg (le_max_left ..) hj)
    (by linarith only [hold,le_max_right (0:ℝ) (j-k)])
  linarith only [hdiag,hmax,heq]

/-- The native positive diagonal estimate works with any lower price for the
independent-half integral, including credits from its exterior Gram records. -/
theorem positiveVariancePrice_le_withCredit
    (credit : ∀ L,Finset ℤ → Choice ((productionData H).CL.T L) → ℝ)
    (hcredit : ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ ω : Choice ((productionData H).CL.T L),IsSelection ω →
      NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω →
        credit L B ω ≤ monomial ((productionData H).CL.πt L) ω*
          varJ0 (productionData H) L B ω (envM (productionData H) L ω)+remainder c L B)) :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ ω : Choice ((productionData H).CL.T L),IsSelection ω →
      NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω →
      positiveVariancePrice U H L B ω ≤ varianceWordWithCredit U H L B ω (credit L B ω)+remainder c L B) := by
  obtain ⟨cd,hcd,td⟩ := physical_native_positive_diagonal U H
  obtain ⟨cj,hcj,tj⟩ := hcredit
  let D := productionData H
  let cap := Real.exp D.CL.S*Real.cosh D.CL.A
  let price := Real.exp D.GB.U₀
  have hcap : 0 ≤ cap := mul_nonneg (Real.exp_nonneg _) (Real.cosh_pos _).le
  have hp0 : 0 ≤ price := Real.exp_nonneg _
  let c := (cap*price)*cd
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg hcap hp0) hcd
  refine ⟨c+cj,add_nonneg hc hcj,?_⟩
  filter_upwards [td,tj,eventually_ge_atTop 1] with L hd hj hL
  intro C hC hi B hB hY ω hsel hw
  let main := (1+scaleU blockScale M₀ Qc stageTau L)*D.Y L B
  let γ := monomial (D.CL.πt L) ω
  let π := monomial (D.CL.π L) ω
  let J := varJ0 D L B ω (envM D L ω)
  let δ := cd*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B
  have hd0 : 0 ≤ δ := mul_nonneg (mul_nonneg hcd (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ _)
  have hpriced : π*price*δ ≤ remainder c L B := by
    have hπ := cooked_monomial_cap U H L ω hsel
    have hδ : (L:ℝ)^(-(1/250:ℝ)) ≤ (L:ℝ)^(-cancellationDecay) := Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hL) (by norm_num [cancellationDecay])
    calc _ ≤ cap*price*δ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hπ hp0) hd0
         _ = c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B := by dsimp only [δ,c];ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ hc) (density_nonneg _ _)
  have hdiag := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hd C hC hi B hB hY ω hsel hw)) (monomial_πt_nonneg (D:=D) L ω)
  have hm : γ*((main+δ)*selProd D L ω*price)=(main*π)*price+π*price*δ := by
    dsimp only [γ,π]
    rw [monomial_π_eq (D:=D) L ω]
    ring
  have hd' : γ*positiveDiagonal H L B ω ≤ (main*π)*price+remainder c L B :=
    hdiag.trans ((le_of_eq hm).trans (add_le_add le_rfl hpriced))
  have hJ := hj C hC hi B hB hY ω hsel hw
  have heq : (main*π)*price+(main*π)*D.GB.Rerr=(main*π)*D.B := (mul_add ..).symm
  have he : 0 ≤ remainder cj L B := mul_nonneg (mul_nonneg hcj (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ _)
  dsimp only [positiveVariancePrice,varianceWordWithCredit]
  rw [JointClosing.remainder_add]
  exact price_monotone he hd' hJ heq

/-- The positive Gram diagonal and independent-half integrals in the native
variance charge are fully priced, at every support cardinality. -/
theorem positiveVariancePrice_le_priced :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ ω : Choice ((productionData H).CL.T L),IsSelection ω →
      NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω →
      positiveVariancePrice U H L B ω ≤ pricedVarianceWord U H L B ω+remainder c L B) :=
  positiveVariancePrice_le_withCredit U H (oldVarianceCredit U H) (physical_old_variance_credit U H)

/-- Every one-block native word has the physical centered price. On words
with two or more native tags the signed value or the same full price may be used. -/
noncomputable def pricedVarianceLoss (L : ℕ) (B : Finset ℤ) :=
  open Classical in ∑ ω ∈ univ.filter (fun ω : Choice ((productionData H).CL.T L) => IsSelection ω),
    let raw := -term ((productionData H).FS.lam L) ((productionData H).CL.ζ L) (Fₗ L B) ω
    if ω∈oneBlockVarianceWords U H L then pricedVarianceWord U H L B ω else
      if NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω then min raw (pricedVarianceWord U H L B ω) else raw

/-- Aggregated native prices, retaining the original signed alternatives for
selections of two or more atoms. -/
noncomputable def lossAtWordPrices (L : ℕ) (B : Finset ℤ) (price : Choice ((productionData H).CL.T L) → ℝ) :=
  open Classical in ∑ ω ∈ univ.filter (fun ω : Choice ((productionData H).CL.T L) => IsSelection ω),
    let raw := -term ((productionData H).FS.lam L) ((productionData H).CL.ζ L) (Fₗ L B) ω
    if ω∈oneBlockVarianceWords U H L then price ω else
      if NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω then min raw (price ω) else raw

private theorem finite_allocation {T : Type} [Fintype T] [DecidableEq T] (s q : T → Prop)
    [DecidablePred s] [DecidablePred q] (W : Finset T) (hW : ∀ t∈W,q t)
    (v p r : T → ℝ) (e : ℝ) (he : 0 ≤ e) (hv : ∀ t,s t → q t → v t ≤ p t+e)
    (hr : ∀ t,s t → q t → r t ≤ p t+e) (n : ℕ) (hc : ∀ W' : Finset T,(∀ t∈W',q t) → W'.card ≤ n) :
    (∑ t∈univ.filter s,if t∈W then v t else r t) ≤
      (∑ t∈univ.filter s,if t∈W then p t else if q t then min (r t) (p t) else r t)+(n:ℝ)*e := by
  let S := univ.filter s
  have hx (t : T) (ht : t∈S) :
      (if t∈W then v t else r t) ≤ (if t∈W then p t else if q t then min (r t) (p t) else r t)+(if q t then e else 0) := by
    have h := (mem_filter.mp ht).2
    by_cases hw : t∈W
    · simpa only [hw,hW t hw,ite_true] using hv t h (hW t hw)
    by_cases hq : q t
    · simp only [hw,ite_false,hq,ite_true]
      by_cases hp : r t ≤ p t
      · rw [min_eq_left hp];exact le_add_of_nonneg_right he
      · rw [min_eq_right (le_of_not_ge hp)];exact hr t h hq
    · simp only [hw,ite_false,hq,add_zero,le_rfl]
  have hsum := sum_le_sum hx
  rw [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul] at hsum
  have hcard : ((S.filter q).card:ℝ) ≤ n := Nat.cast_le.mpr (hc _ (fun _ hx => (mem_filter.mp hx).2))
  exact hsum.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard he))

/-- A common per-word error at the actual native comparisons pays only the
fixed number of such selections, even with an arbitrary supplied word price. -/
theorem positiveVarianceLoss_le_withWordPrices
    (price : ∀ L,Finset ℤ → Choice ((productionData H).CL.T L) → ℝ)
    (hprice : ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ ω : Choice ((productionData H).CL.T L),IsSelection ω →
      NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω →
        positiveVariancePrice U H L B ω ≤ price L B ω+remainder c L B)) :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      positiveVarianceLoss U H L B ≤ lossAtWordPrices U H L B (price L B)+remainder c L B) := by
  classical
  obtain ⟨c,hc,ht⟩ := hprice
  obtain ⟨c',hc',ht'⟩ := physical_native_variance_price U H
  let n := prefixChoiceCount (hMR:=hMR) (hFour:=hFour) U
  refine ⟨(n:ℝ)*(c+c'),mul_nonneg (Nat.cast_nonneg _) (add_nonneg hc hc'),?_⟩
  filter_upwards [ht,ht'] with L hL hs
  intro C hC hi B hB hY
  let D := productionData H
  let r (ω : Choice (D.CL.T L)) := -term (D.FS.lam L) (D.CL.ζ L) (Fₗ L B) ω
  let error := remainder (c+c') L B
  have e0 {a : ℝ} (ha : 0 ≤ a) : 0 ≤ remainder a L B := mul_nonneg (mul_nonneg ha (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ _)
  have hpos (ω : Choice (D.CL.T L)) (hsel : IsSelection ω) (hw : NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω) :
      positiveVariancePrice U H L B ω ≤ price L B ω+error := by
    rw [show error=remainder c L B+remainder c' L B from JointClosing.remainder_add ..]
    exact (hL C hC hi B hB hY ω hsel hw).trans (add_le_add le_rfl (le_add_of_nonneg_right (e0 hc')))
  have hraw (ω : Choice (D.CL.T L)) (hsel : IsSelection ω) (hw : NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω) :
      r ω ≤ price L B ω+error := by
    have ha := (neg_le_abs _).trans (nativeVariancePrice_bound U H L B ω hsel hw)
    have hb := hs C hC hi B hB hY ω hw
    have hp := hL C hC hi B hB hY ω hsel hw
    calc r ω ≤ nativeVariancePrice U H L B ω := ha
         _ ≤ positiveVariancePrice U H L B ω+remainder c' L B := hb
         _ ≤ (price L B ω+remainder c L B)+remainder c' L B := add_le_add hp le_rfl
         _ = _ := by rw [add_assoc,←JointClosing.remainder_add]
  let q (ω : Choice (D.CL.T L)) := NativeVarianceWord (hMR:=hMR) (hFour:=hFour) U L ω
  let _ : DecidablePred q := fun _ => Classical.propDecidable _
  have hsum := finite_allocation (T:=Choice (D.CL.T L)) IsSelection q
    (oneBlockVarianceWords U H L) (oneBlockVarianceFilter U H L).property (positiveVariancePrice U H L B)
    (price L B) r error (e0 (add_nonneg hc hc')) hpos hraw n (native_word_count U H L)
  have rem : (n:ℝ)*error=remainder ((n:ℝ)*(c+c')) L B := by dsimp only [error,remainder];ring
  rw [rem] at hsum
  exact hsum

/-- All replacement errors here occur on native words, whose total number
is independent of the growing number of tail primes. -/
theorem positiveVarianceLoss_le_priced :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      positiveVarianceLoss U H L B ≤ pricedVarianceLoss U H L B+remainder c L B) :=
  positiveVarianceLoss_le_withWordPrices U H (pricedVarianceWord U H) (positiveVariancePrice_le_priced U H)

/-- The remaining signed allocation at a specified credit on the selected
mean. Both the exact physical fold price and its spectral lower bound can be used. -/
def PricedVarianceAllocation (credit : Bool → ℕ → Finset ℤ → ℝ) (h : ℝ) : Prop :=
  ∃ e : ℕ → ℝ,Tendsto e atTop (𝓝 0) ∧ ∃ c : ℝ,0 ≤ c ∧
    Param.AtCounterexamples params (productionData H).Y fun L B =>
      63*pricedVarianceLoss U H L B -(credit true L B+credit false L B)/2 +
        (1+scaleU blockScale M₀ Qc stageTau L)*retainedBackgroundPrice H L*(productionData H).Y L B ≤
        (64*h+e L)*(productionData H).Y L B+remainder c L B

section Final

variable (g : FoldGrams hW A)
local notation "Native" => signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g)
variable (K : ComplementBounds (prefixOnly (blockRefinement (refinementOfMiddle
  (U.toPrefix (hMR := hMR) (hFour := hFour) prices)
  (signedMiddleRefinements (hMR := hMR) (hFour := hFour) U (sideInputs hW A g))))) d)

/-- Allocation after the physical threshold, density cutoff, and variance
restoration have all been paid on every native selection. -/
def PricedVarianceBlockBound (h : ℝ) : Prop :=
  let P := transferSingletonBounds U g (blockRefinement_middle Native) K
  PricedVarianceAllocation U P (matchingMeanCredit U g P) h

private theorem price_absorb {x y z t v r e : ℝ} (hx : x ≤ y+e) (h : 63*y-z+t ≤ v+r) :
    63*x-z+t ≤ v+(r+63*e) := by linarith

theorem positiveVarianceBlockBound_of_priced {h : ℝ} (hb : PricedVarianceBlockBound U g K h) :
    PositiveVarianceBlockBound U g K h := by
  let P := transferSingletonBounds U g (blockRefinement_middle Native) K
  obtain ⟨u,hu,c,hc,ht⟩ := hb
  obtain ⟨d,hd,hs⟩ := positiveVarianceLoss_le_priced U P
  refine ⟨u,hu,c+63*d,add_nonneg hc (mul_nonneg (by norm_num) hd),?_⟩
  filter_upwards [ht,hs] with L hL hS
  intro C hC hi B hB hY
  have he : remainder c L B+63*remainder d L B=remainder (c+63*d) L B := by unfold remainder;ring
  rw [←he]
  exact price_absorb (hS C hC hi B hB hY) (hL C hC hi B hB hY)

end Final
end Sarkozy.RecordInduction.Selected.Repair
