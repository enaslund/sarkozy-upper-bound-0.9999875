module

public import Sarkozy.UpperComparison.OldRecords
public import Sarkozy.ComparisonLawPaper.Upper

/-! The §26a operator bounds are on tests of the emitted half. Some of its
records observe only six or twelve field labels. The cut form and its old
half norm are exactly the two-layer form and norm on the corresponding pullbacks. -/

@[expose] public section

open Finset

namespace Sarkozy.RecordInduction.UpperRepair

open Sarkozy.PartV Sarkozy.RecordExpansion Sarkozy.UpperComparison Sarkozy.ComparisonLawPaper
  Sarkozy.Labellings Sarkozy.Recentering Sarkozy.Structured

variable {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ i, Fact (pr i).Prime]
  (hne : UpperNonempty pr) {t : PType × PType} (φ : t.1.Pat × t.2.Pat)

abbrev halfTest := (reservedCut.Half → BlockLabel pr) → ℝ

def pullTest (F : halfTest pr) := F ∘ upHalf (t.1.pat φ.1) (t.2.pat φ.2)

noncomputable abbrev observedForm
    (μ : FiniteLaw (t.1.field.Obj × t.2.field.Obj × Fin 2 → BlockLabel pr)) (F G : halfTest pr) :=
  recChangeForm pr hne t μ (pullTest pr φ F) (pullTest pr φ G)

noncomputable abbrev observedNorm (F : halfTest pr) :=
  mnrm (recHalf pr hne t) (recU pr hne t) (pullTest pr φ F)

/-- Both the replacement law and the original law are read through the same half emission. -/
theorem emitted_form (μ : FiniteLaw (t.1.field.Obj × t.2.field.Obj × Fin 2 → BlockLabel pr))
    (hμ : LayersSupported μ (recHalf pr hne t)) (F G : halfTest pr) :
    reservedCut.form (signedIntegral (emit μ (upEmission (t.1.pat φ.1) (t.2.pat φ.2))).weight -
      signedIntegral (upComponent (upperBlockFieldLaws pr hne) (true, ⟨t, φ⟩)).weight) F G =
      observedForm pr hne φ μ F G := by
  let E := upEmission (t.1.pat φ.1) (t.2.pat φ.2)
  change reservedCut.form (signedIntegral (emit μ E).weight - signedIntegral (emit (recOld pr hne t) E).weight) F G = _
  rw [show reservedCut.form (signedIntegral (emit μ E).weight - signedIntegral (emit (recOld pr hne t) E).weight) F G =
    reservedCut.form (signedIntegral (emit μ E).weight) F G -
    reservedCut.form (signedIntegral (emit (recOld pr hne t) E).weight) F G from rfl]
  dsimp only [E]
  rw [upEmission_form, upEmission_form]
  have hN := pair_density_eq μ (recHalf pr hne t) hμ (pullTest pr φ F) (pullTest pr φ G)
  have hO := pair_density_eq (recOld pr hne t) (recHalf pr hne t) (upper_layersSupported pr hne _ _)
    (pullTest pr φ F) (pullTest pr φ G)
  simp only [pullTest, Function.comp_apply] at hN hO
  rw [hN, hO]
  unfold observedForm recChangeForm centredForm pullTest
  ring

theorem emitted_norm (F : halfTest pr) :
    Real.sqrt (∑ x, plusMarginal reservedCut
      (upComponent (upperBlockFieldLaws pr hne) (true, ⟨t, φ⟩)).weight x * (F x * F x)) =
      observedNorm pr hne φ F := by
  change Real.sqrt (∑ x, plusMarginal reservedCut
    (emit (recOld pr hne t) (upEmission (t.1.pat φ.1) (t.2.pat φ.2))).weight x * (F x * F x)) = _
  rw [upEmission_halfNorm]
  have h := half_density_eq (recOld pr hne t) (recHalf pr hne t) (upper_layersSupported pr hne _ _)
    (pullTest pr φ F)
  simp only [pullTest, Function.comp_apply] at h
  rw [h]
  exact Real.sqrt_sq (Real.sqrt_nonneg _)

end Sarkozy.RecordInduction.UpperRepair
