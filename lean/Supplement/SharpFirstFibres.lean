module

public import Supplement.ClosingPaper
public import Supplement.SharpFirstFibrePrice
public import Sarkozy.EnvelopeEnergiesPaper.MiddleFolds

/-! The sharp first-stage estimate at the published density exponent follows
from moments of the outside reference on the active fibres. The actual middle
records supply the sharp folds and spectator moments, and the finite expansion
supplies the total density-linear remainder. -/

@[expose] public section

open Filter Finset
open scoped Topology

namespace Sarkozy.RecordInduction.BlockClosing

open Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.Comparison Sarkozy.EnvelopeEnergiesPaper
  Sarkozy.EnvelopeInputsBlock Sarkozy.FirstStagePaper Sarkozy.Functional Sarkozy.GramBracketPaper
  Sarkozy.PaperFrame Sarkozy.PartVLaws Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice
  Sarkozy.Structured Sarkozy.TheoremC

variable {Bk : Type} [Fintype Bk] [DecidableEq Bk] {blockOf : PaperJ0 → Bk}
  {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle}
  {spec : ∀ b, PaperBlockSpec blockOf b} {In : FirstStageInputs blockOf} {Gi : GramInputs blockOf spec}

variable (F : PhysicalRecords hW hMR hFour spec In Gi)
local notation "D" => F.toData

/-- Only active sharp/spectator fibres at the published least counterexamples
need a density estimate. The `CoupledFibreMoment` uses their actual outside
reference energy and the published density exponent. -/
def PhysicalRecords.SharpFibreMoments : Prop :=
  ∃ ε : ℕ → ℝ, (∀ L, 0 ≤ ε L) ∧ Tendsto ε atTop (𝓝 0) ∧ ∃ c : ℝ, 0 ≤ c ∧
    Param.AtCounterexamples params F.toData.Y (fun L A =>
      ∀ σ : (∀ b, Option (F.toData.FS.Ib L b)), σ ≠ (fun _ => none) → ∀ j,
      1 ≤ countVec (F.toData.FS.tag L) σ j → ∀ f : (∀ b, CPiece D L b),
      (∀ b, cpieceCoef D L σ j b (f b) ≠ 0) →
      (∀ b, cpieceIsMu D L b (f b) = false → isSharpPiece D L b (f b) = false →
        0 < cpieceW D L b (f b)) →
      CoupledFibreMoment D L A f params.densityExponent (ε L) c)

theorem paper_theta_pos : 0 < params.densityExponent := by norm_num [params]
theorem paper_theta_le : params.densityExponent ≤ 12/11 := by norm_num [params]

/-- The sharp folds and normalized record moments for this physical first stage
are valid at the published density and price exponents. -/
noncomputable def PhysicalRecords.firstStageMoments :
    FirstStageMoments F.toData.FS params.densityExponent :=
  FirstStageMoments.ofAtoms (paperStageMoments hW spec (TailCorrCore.tailInputsCorr hW hMR hFour) In
    (paperStageMoments_proved hW In paper_theta_pos paper_theta_le spec))

/-- The aggregate sharp-term estimates and their density-linear remainder,
derived from the folded and spectator moments of the physical records and the
outside fibre estimates. -/
theorem PhysicalRecords.sharpFirstTerms (H : F.SharpFibreMoments) : SharpFirstTerms D := by
  obtain ⟨ε,hε,hlim,c,hc,hfib⟩ := H
  let M := F.firstStageMoments
  have spectator (L : ℕ) (b : _) (x : CPiece D L b) (h1 : cpieceIsMu D L b x = false)
      (h2 : isSharpPiece D L b x = false) : RecordMoment (cpieceK D L b x) params.densityExponent := by
    rcases x with (_ | t) | ⟨i, _ | t⟩
    · simp [cpieceIsMu] at h1
    · exact M.momA L b t
    · simp [isSharpPiece] at h2
    · cases t
      · exact M.mom L b i
      · exact M.mom' L b i
  have hrem (L : ℕ) (A : Finset ℤ) : 0 ≤ remainder c L A :=
    mul_nonneg (mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (density_nonneg _ _)
  let B := Real.exp (∑ j, (F.toData.FS.dT j + F.toData.FS.vT j))
  refine ⟨ε, hε, hlim, B * Real.exp F.toData.FS.P * c, mul_nonneg (mul_nonneg (Real.exp_pos _).le
    (Real.exp_pos _).le) hc, fun L A σ => maxWeight (F.toData.FS.dprice L) (F.toData.FS.vprice L) σ *
      Real.exp F.toData.FS.P * remainder c L A, ?_, ?_⟩
  · filter_upwards [hfib] with L hL
    intro C hC hind A hA hY σ hσ j hj
    have hm := coupled_weighted_mass_le D (by norm_num [decay]) L σ j
    have ht := coupled_weighted_le D L σ j
      (fun f => diagonalIntegral (tensorLaw fun b => cpieceK D L b (f b)) (blockLift paperM0 _ paperTail L A))
      (fun f => (∏ b, cpieceM D L b (f b)) * remainder c L A) ((1+ε L) * F.toData.Y L A) (fun f hf =>
        term_bound_of_fibre_price L paper_theta_pos (M.fold L) (spectator L) A f hf
          (fun hs => coupledFibrePrice_of_moment paper_theta_pos (hL C hC hind A hA hY σ hσ j hj f hf hs)))
    have htag : (∏ b, ∑ t, |cpieceCoef D L σ j b t| * cpieceG D L b t) =
        tagWeight (F.toData.FS.tag L) (F.toData.FS.dprice L) (F.toData.FS.vprice L) (F.toData.FS.pvar L) j σ :=
      prod_congr rfl fun b _ => csum_pieceWeight D L σ j b
    rw [htag] at ht
    rw [coupled_expansion D L σ j]
    refine ht.trans (add_le_add_right ?_ _)
    simp_rw [← mul_assoc, ← sum_mul]
    exact mul_le_mul_of_nonneg_right hm (hrem L A)
  · apply Filter.Eventually.of_forall
    intro L C _ _ A _ _
    have hsum := sum_maxWeight_le (TheoremCBlock.Structured.dprice_nonneg D L)
      (TheoremCBlock.Structured.vprice_nonneg D L)
    have hB : Real.exp _ ≤ B := Real.exp_le_exp.mpr (TheoremCBlock.Structured.sum_prices_le_totals D L)
    simp only [← sum_mul]
    have heq : remainder (B * Real.exp F.toData.FS.P * c) L A = B * Real.exp F.toData.FS.P * remainder c L A := by
      unfold remainder
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hsum.trans hB) (Real.exp_pos _).le) (hrem L A)

end Sarkozy.RecordInduction.BlockClosing
