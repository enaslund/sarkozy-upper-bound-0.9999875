module

public import Supplement.PhysicalUpperLineSelected
public import Supplement.PhysicalUpperLineShiftLaw

/-! A concrete choice of accepting laws for the ten residual records.
Using these laws leaves their two measured forms and state budgets to be
bounded. Each full block half marginal is the one used by the old record. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair
open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.BlockSpecPaper Sarkozy.HsumProof
open Sarkozy.UpperComparison Sarkozy.RecordInduction.UpperRepair Sarkozy.Labellings
open Sarkozy.ComparisonLawPaper Sarkozy.CancellationSteps Sarkozy.MainTarget Sarkozy.BlockAnchor Sarkozy.FirstStagePaper

theorem translation_upper_primes (b : UpperPrice.UpperBlock) (i) : 2^47≤primes b.2.val i := by
  have h := siteStart_le_blockLeast b.2.val
  rw [site b] at h
  exact ((le_trans (by decide : 2^47≤P3) (P3_le_bandStart b.1)).trans h).trans (blockLeast_le _ i)

noncomputable abbrev translationLaw (w : Target.Weil) (A : LocalInputs) (b : UpperPrice.UpperBlock)
    {t} (φ : pattern t) := TranslationRepair.layer φ (primes b.2.val)
      (upperNe w (upperConfig A b)) (translation_upper_primes b) w

theorem translationLaw_full_marginals (w : Target.Weil) (A : LocalInputs) (b : UpperPrice.UpperBlock)
    {t} (φ : pattern t) (k : Fin 2) (g : (t.1.field.Obj × t.2.field.Obj → BlockLabel (primes b.2.val))→ℝ) :
    (translationLaw w A b φ).law.expect (fun y=>g (layerOf y k)) =
      (recOld (primes b.2.val) (upperNe w (upperConfig A b)) t).expect (fun y=>g (layerOf y k)) :=
  TranslationRepair.full_marginals φ _ _ (translation_upper_primes b) w k g

/-- Signed estimates for a fixed law at the original aggregate band caps.
The per-record prices may differ between emission patterns. -/
structure TranslationLinePrices (w : Target.Weil) (A : LocalInputs) where
  cs : UpperPrice.UpperBlock → UpIdx → ℝ
  ca : UpperPrice.UpperBlock → UpIdx → ℝ
  cs_nonneg : ∀ b j,lineRemaining j.2.1=true → 0≤cs b j
  ca_nonneg : ∀ b j,lineRemaining j.2.1=true → 0≤ca b j
  forms : ∀ b t,lineRemaining t=true → ∀ φ,upperFate (ordinary t φ)=.changed →
    let D := translationLaw w A b φ
    let pr := primes b.2.val
    let hn := upperNe w (upperConfig A b)
    let r := BlockSpecPaper.blockScale b.2.val
    ∀ f g, let B := observedForm pr hn φ D.law
           let n := observedNorm pr hn φ
           |(B f g+B g f)/2| ≤ cs b (ordinary t φ)*r*n f*n g ∧
           |(B f g-B g f)/2| ≤ ca b (ordinary t φ)*r*n f*n g
  ledger : ∀ b t,lineRemaining t=true →
    (∑j∈changedOf t,cs b j)≤((UpperPrice.stateCap b.1 t).1:ℝ) ∧
    (∑j∈changedOf t,ca b j)≤((UpperPrice.stateCap b.1 t).2:ℝ)

noncomputable def TranslationLinePrices.toRemaining {w A} (P : TranslationLinePrices w A) : RemainingLineRecords w A where
  cs := P.cs
  ca := P.ca
  cs_nonneg := P.cs_nonneg
  ca_nonneg := P.ca_nonneg
  layer b t ht φ hc := { toLayerLaw := translationLaw w A b φ
                         sym := fun f g=>(P.forms b t ht φ hc f g).1
                         skew := fun f g=>(P.forms b t ht φ hc f g).2 }
  ledger := P.ledger

end Sarkozy.RecordInduction.Selected.Repair
