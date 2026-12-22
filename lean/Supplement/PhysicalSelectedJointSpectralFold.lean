module

public import Supplement.PhysicalSelectedJointTiltedPieces

/-! The fold restoration price with an explicit one-dimensional coefficient
on every selected middle piece. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Production

private theorem divided_discriminant (x T : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    foldDiscriminant x T c/(1+c) = √((c/(1+c))*(T^2-x^2/(1+c))) := by
  have hp : 0<1+c := by linarith
  have e : c*((1+c)*T^2-x^2)/(1+c)^2 = (c/(1+c))*(T^2-x^2/(1+c)) := by field_simp
  rw [←e,Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq hp.le]
  rfl

/-- Enlarging the chi-square used in the lower branch decreases the
certified fold mean. This also holds where the square root vanishes. -/
theorem foldChiBranch_antitone {x T c d : ℝ} (hx : 0≤x) (hc : 0≤c) (hcd : c≤d) :
    foldChiBranch x T d ≤ foldChiBranch x T c := by
  have hd := hc.trans hcd
  have hp : 0<1+c := by linarith
  have hq : 0<1+d := by linarith
  have hpq : 1+c ≤ 1+d := add_le_add le_rfl hcd
  have hs : c/(1+c) ≤ d/(1+d) := by
    rw [div_le_div_iff₀ hp hq];linarith
  have hm : T^2-x^2/(1+c) ≤ T^2-x^2/(1+d) := sub_le_sub_left (div_le_div_of_nonneg_left (sq_nonneg _) hp hpq) _
  have hdisc : foldDiscriminant x T c/(1+c) ≤ foldDiscriminant x T d/(1+d) := by
    rw [divided_discriminant _ _ hc,divided_discriminant _ _ hd]
    by_cases h : 0≤T^2-x^2/(1+c)
    · exact Real.sqrt_le_sqrt (mul_le_mul hs hm h (div_nonneg hd hq.le))
    · rw [Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (div_nonneg hc hp.le) (le_of_not_ge h))]
      exact Real.sqrt_nonneg _
  unfold foldChiBranch
  rw [sub_div,sub_div]
  exact sub_le_sub (div_le_div_of_nonneg_left hx hp hpq) hdisc

end Sarkozy.RecordInduction.Production

namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Finset Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.PartV Sarkozy.PaperFrame
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.Production Sarkozy.EnvelopeEnergiesPaper Sarkozy.Variance
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.FirstStagePaper

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) {G : Refinement (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily}
  {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (I := (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily)
    (prefixOnly (I := U.toPrefix (hMR := hMR) (hFour := hFour) prices) G) d)

/-- The price has no marginal law as a parameter. On the first 26 pieces
it uses both the uniform range and chi-square. On each tilted piece it uses
the checked chi-square of its actual reweighted chamber law. -/
noncomputable def spectralFoldPrice (L : ℕ) (B : Finset ℤ) (b : Blk) (i : Fin 33) :=
  let x := max 0 (rootCarryMain U H L B b i)
  let T := foldOrbitMain U H L B b
  if i.val<26 then max (x/uniformPieceMaximum i) (foldChiBranch x T (uniformPieceChi i)) else
    max 0 (foldChiBranch x T ((tiltedChiUnits i:ℝ)/10^13))

/-- The explicit price is available simultaneously at both physical old
fold orientations without loss to an error depending on the selected block. -/
theorem spectralFoldPrice_le {b : Blk} {i : Fin 33} (hs : blockSite b=.inl i)
    (roots : TiltedPrimeRows) (L : ℕ) (B : Finset ℤ) (j : Fin 2) :
    spectralFoldPrice U H L B b i ≤ restoredFoldPrice U H L B b i j := by
  let hn := blockNonempty hW b
  let x := max 0 (rootCarryMain U H L B b i)
  let T := foldOrbitMain U H L B b
  by_cases hi : i.val<26
  · simp [spectralFoldPrice,restoredFoldPrice,pieceFoldCap,pieceFoldChi,hi]
  · rw [spectralFoldPrice,ite_eq_right hi,restoredFoldPrice]
    change max 0 (foldChiBranch x T _) ≤ max (x/pieceFoldCap b i hn j) (foldChiBranch x T (pieceFoldChi b i hn j))
    have hc : 0≤pieceFoldChi b i hn j := by
      rw [pieceFoldChi,ite_eq_right hi,chiSq]
      exact sum_nonneg fun y _ => div_nonneg (sq_nonneg _) ((foldHalfLaw (primes b) hn j).nonneg y)
    have hM : 0≤pieceFoldCap b i hn j := by rw [pieceFoldCap,ite_eq_right hi];exact zero_le_one.trans (one_le_rootFoldMaximum ..)
    exact max_le_max (div_nonneg (le_max_left ..) hM) (foldChiBranch_antitone (le_max_left ..) hc
      (pieceFoldChi_le_tilted_table hs (by omega) hn roots j))

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
