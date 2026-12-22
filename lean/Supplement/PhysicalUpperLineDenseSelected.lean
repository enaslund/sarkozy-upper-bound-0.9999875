module

public import Supplement.PhysicalUpperLineDenseBlock
public import Supplement.PhysicalUpperLineSwapSelected

/-! An explicit dense-law route for all eight LR/RL records at the selected
upper primes. Both LE mixtures reuse the four uncorrected LE components;
the EL law uses one. Equal division of each state budget is a sufficient
per-record price test. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair.DenseRecords

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.BlockSpecPaper Sarkozy.HsumProof
open Sarkozy.UpperComparison Sarkozy.RecordInduction.UpperRepair Sarkozy.Labellings
open Sarkozy.ComparisonLawPaper Sarkozy.CancellationSteps Sarkozy.MainTarget Sarkozy.BlockAnchor Sarkozy.FirstStagePaper

theorem prime_ge_P3 (b : UpperPrice.UpperBlock) (i) : P3 ≤ primes b.2.val i := by
  have h := siteStart_le_blockLeast b.2.val
  rw [site b] at h
  exact ((P3_le_bandStart b.1).trans h).trans (blockLeast_le _ i)

theorem primeWeil (w : Target.Weil) (b : UpperPrice.UpperBlock) (i) : WeilBound (ZMod (primes b.2.val i)) :=
  weilBound_of_target w _ (ne_of_gt (lt_of_lt_of_le (by decide : 2 < P3) (prime_ge_P3 b i)))

noncomputable abbrev rawEstimates (w : Target.Weil) (A : LocalInputs) (b : UpperPrice.UpperBlock)
    (v : Fin 3) (a : Fin 4) :=
  let hn := upperNe w (upperConfig A b)
  ∀ i, LE.InvariantEstimates (DenseMerge.rawPair v a (prime_ge_P3 b i) (blockPrimes_mod_ge _ i).1
    (primeWeil w b i) (hn.one _ _ i)) (DenseMerge.oldMarginal (s := DenseMerge.isRL v) (hn.two _ _ i))

/-- Five uncorrected prime pairs supply every dense repair on an upper block. -/
structure Corrections (w : Target.Weil) (A : LocalInputs) where
  le : ∀ b a, rawEstimates w A b 0 a
  el : ∀ b, rawEstimates w A b 2 0

noncomputable def componentBlock (w : Target.Weil) (A : LocalInputs) (b : UpperPrice.UpperBlock) (v : Fin 3)
    (data : ∀ a, rawEstimates w A b v a) (φ : pattern (LineSwap.state (DenseMerge.isRL v)))
    (hc : upperFate (ordinary _ φ)=.changed) :=
  DenseMerge.denseBlockLayer (primes b.2.val) (upperNe w (upperConfig A b)) v (prime_ge_P3 b)
    (fun i => (blockPrimes_mod_ge _ i).1) (primeWeil w b) (fun i a => data a i) φ hc

/-- Bands 0 through 300 use mixture II. The final nine use mixture I. -/
def leVariant (k : Fin 310) : Fin 3 := if k.val < 301 then 1 else 0

theorem leVariant_weights (k : Fin 310) (a : Fin 4) :
    DenseMerge.weight (leVariant k) a = leWeight k a := by
  unfold leVariant leWeight
  split <;> rfl

/-- The band fixes one LE law for both forms on each LR record. The RL law is the EL component. -/
noncomputable def law {w : Target.Weil} {A : LocalInputs} (D : Corrections w A)
    (b : UpperPrice.UpperBlock) :
    (s : Bool) → (φ : pattern (LineSwap.state s)) → upperFate (ordinary _ φ)=.changed →
      LayerLaw (primes b.2.val) (upperNe w (upperConfig A b)) (LineSwap.state s) φ
  | false, φ, hc => if b.1.val < 301 then componentBlock w A b 1 (D.le b) φ hc else componentBlock w A b 0 (D.le b) φ hc
  | true, φ, hc => componentBlock w A b 2 (fun _ => D.el b) φ hc

noncomputable def perRecord (k : Fin 310) (t : PType × PType) (skew : Bool) : ℝ :=
  ((if skew then (UpperPrice.stateCap k t).2 else (UpperPrice.stateCap k t).1 : ℚ) : ℝ) / (changedOf t).card

/-- Two measured forms on the actual corrected mixtures against the old law,
at the equal shares of the printed symmetric and skew state budgets. -/
def Prices {w : Target.Weil} {A : LocalInputs} (D : Corrections w A) : Prop :=
  ∀ b s φ, ∀ hc : upperFate (ordinary (LineSwap.state s) φ)=.changed,
    let pr := primes b.2.val
    let hn := upperNe w (upperConfig A b)
    let B := observedForm pr hn φ (law D b s φ hc).law
    let norm := observedNorm pr hn φ
    let r := BlockSpecPaper.blockScale b.2.val
    ∀ f g, |(B f g+B g f)/2| ≤ perRecord b.1 (LineSwap.state s) false*r*norm f*norm g ∧
      |(B f g-B g f)/2| ≤ perRecord b.1 (LineSwap.state s) true*r*norm f*norm g

private theorem share_nonneg (k : Fin 310) (s skew : Bool) : 0 ≤ perRecord k (LineSwap.state s) skew := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  cases skew
  · exact_mod_cast (remaining_state_caps k s).1
  · exact_mod_cast (remaining_state_caps k s).2.1

private theorem sum_share (k : Fin 310) (s skew : Bool) :
    (∑ j ∈ changedOf (LineSwap.state s), perRecord k j.2.1 skew) =
    ((if skew then (UpperPrice.stateCap k (LineSwap.state s)).2 else (UpperPrice.stateCap k (LineSwap.state s)).1 : ℚ):ℝ) := by
  let t := LineSwap.state s
  have eq : (∑ j ∈ changedOf t, perRecord k j.2.1 skew) = ∑ _ ∈ changedOf t, perRecord k t skew :=
    sum_congr rfl fun j hj => congrArg (fun t => perRecord k t skew) (mem_filter.mp hj).2.2
  change (∑ j ∈ changedOf t, perRecord k j.2.1 skew) = _
  rw [eq,sum_const,nsmul_eq_mul]
  have pos : (0:ℝ)<(changedOf t).card := Nat.cast_pos.mpr (remaining_state_caps k s).2.2
  unfold perRecord
  field_simp
  rfl

noncomputable def pricedLayer {w : Target.Weil} {A : LocalInputs} (D : Corrections w A) (P : Prices D)
    (b : UpperPrice.UpperBlock) (s : Bool) :
    LineLayers (primes b.2.val) (upperNe w (upperConfig A b)) (BlockSpecPaper.blockScale b.2.val)
      (fun t => perRecord b.1 t false) (fun t => perRecord b.1 t true) (LineSwap.state s) :=
  fun φ hc => {
    toLayerLaw := law D b s φ hc
    sym := fun f g => (P b s φ hc f g).1
    skew := fun f g => (P b s φ hc f g).2 }

noncomputable def records {w : Target.Weil} {A : LocalInputs} (D : Corrections w A)
    (P : Prices D) :
    MergeLineRecords w A where
  cs b j := perRecord b.1 j.2.1 false
  ca b j := perRecord b.1 j.2.1 true
  cs_nonneg b j h := by
    rcases remaining_states _ h with eq|eq <;> rw [eq] <;> apply share_nonneg
  ca_nonneg b j h := by
    rcases remaining_states _ h with eq|eq <;> rw [eq] <;> apply share_nonneg
  layer b t ht := onLineStates
    (B := LineLayers _ (upperNe w (upperConfig A b)) (BlockSpecPaper.blockScale b.2.val)
      (fun t => perRecord b.1 t false) (fun t => perRecord b.1 t true))
    (pricedLayer D P b) t ht
  ledger b t ht := by
    obtain ⟨s,rfl⟩ : ∃ s,t=LineSwap.state s := (remaining_states _ ht).elim (fun h=>⟨false,h⟩) (fun h=>⟨true,h⟩)
    exact ⟨(sum_share b.1 s false).le,(sum_share b.1 s true).le⟩

/-- Both prices and the eventual physical comparison are attached to this
particular corrected product at each of the eight changed records. -/
theorem records_law {w : Target.Weil} {A : LocalInputs} (D : Corrections w A) (P : Prices D)
    (b : UpperPrice.UpperBlock) (s : Bool) (ht : mergeLineRemaining (LineSwap.state s) = true)
    (φ : pattern (LineSwap.state s)) (hc : upperFate (ordinary _ φ) = .changed) :
    ((records D P).layer b _ ht φ hc).law = (law D b s φ hc).law := by
  change ((onLineStates (B := LineLayers _ _ _ (fun t => perRecord b.1 t false) (fun t => perRecord b.1 t true))
    (pricedLayer D P b) _ ht) φ hc).law = _
  rw [onLineStates_state]
  rfl

end Sarkozy.RecordInduction.Selected.Repair.DenseRecords
