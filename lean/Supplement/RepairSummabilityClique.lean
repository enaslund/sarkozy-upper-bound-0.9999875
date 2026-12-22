module

public import Supplement.RepairSummabilityTail
public import Sarkozy.CliqueDeletion.Price

/-! The actual square-clique prices and the physical tail fit the published
padding at the selected decay. -/

@[expose] public section

open Finset
namespace Sarkozy.RecordInduction.Selected.Repair

open Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.TheoremC Sarkozy.ComparisonLawPaper
  Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor Sarkozy.MainTarget
  Sarkozy.RecordExpansion Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing

theorem cliqueSelection_le (q : PrefixCoord) :
    MainTarget.paperSelAt (paperAtomMap blockMap) decay (.inl q) ≤ 2 ^ (7610 : ℕ) := by
  rw [MainTarget.paperSelAt_eq]
  unfold BlockAnchor.blockSel
  rw [Fintype.prod_eq_single (prefixPoint blockMap q)
    (fun j hj => absurd (prefixPoint_unique blockMap q j) hj)]
  have hq : (prefixPoint blockMap q).1 = q.1 := rfl
  unfold BlockAnchor.coordSel
  rw [hq]
  have hep : paperEP q.1 = 2 * digitPairs := by
    unfold paperEP
    simp only [q.2, ↓reduceIte, prefixExponent]
  have hne : paperEP q.1 ≠ 1 := by
    rw [hep]
    unfold digitPairs
    norm_num
  simp only [hne, ↓reduceIte]
  rw [hep]
  have hp : (paperPP q.1 : ℝ) ≤ 2 ^ 512 := by
    have h := paperJ0_lt_P4 q.1
    have h' : (paperPP q.1 : ℝ) ≤ (PartV.P4 : ℝ) := by
      unfold paperPP
      exact_mod_cast h.le
    calc (paperPP q.1 : ℝ) ≤ (PartV.P4 : ℝ) := h'
      _ = 2 ^ 512 := by simp only [PartV.P4, Nat.cast_pow, Nat.cast_ofNat]
  have ha : 0 ≤ ((2 * digitPairs : ℕ) : ℝ) * decay := by
    have := Sarkozy.decay_pos.le
    positivity
  calc (paperPP q.1 : ℝ) ^ (((2 * digitPairs : ℕ) : ℝ) * decay)
      ≤ ((2 : ℝ) ^ 512) ^ (((2 * digitPairs : ℕ) : ℝ) * decay) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hp ha
    _ = (2 : ℝ) ^ ((512 : ℝ) * (((2 * digitPairs : ℕ) : ℝ) * decay)) := by
        rw [← Real.rpow_natCast 2 512, ← Real.rpow_mul (by norm_num)]
        norm_num
    _ ≤ (2 : ℝ) ^ ((7610 : ℕ) : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        unfold digitPairs decay
        norm_num
    _ = 2 ^ (7610 : ℕ) := Real.rpow_natCast 2 7610

/-! Sum the selected deletion mass over the entire square-clique prefix. -/
theorem cliqueSum_le (ω : PrefixCoord → ℝ)
    (hω : ∀ q, ω q ≤ 12 / 2 ^ digitPairs) :
    ∑ q, ω q * MainTarget.paperSelAt (paperAtomMap blockMap) decay (.inl q) ≤
      12 / 2 ^ 70 := by
  have hterm : ∀ q, ω q * MainTarget.paperSelAt (paperAtomMap blockMap) decay (.inl q) ≤
      12 / 2 ^ digitPairs * 2 ^ (7610 : ℕ) := by
    intro q
    have hs0 : 0 ≤ MainTarget.paperSelAt (paperAtomMap blockMap) decay (.inl q) :=
      le_trans zero_le_one (MainTarget.one_le_paperSelAt _ Sarkozy.decay_pos.le _)
    exact mul_le_mul (hω q) (cliqueSelection_le q) hs0 (by positivity)
  calc ∑ q, ω q * MainTarget.paperSelAt (paperAtomMap blockMap) decay (.inl q)
      ≤ ∑ _q : PrefixCoord, 12 / 2 ^ digitPairs * (2 : ℝ) ^ (7610 : ℕ) :=
        sum_le_sum fun q _ => hterm q
    _ = (Fintype.card PrefixCoord : ℝ) * (12 / 2 ^ digitPairs * 2 ^ (7610 : ℕ)) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ 2 ^ 512 * (12 / 2 ^ digitPairs * 2 ^ (7610 : ℕ)) :=
        mul_le_mul_of_nonneg_right CliqueDeletion.card_prefixCoord_le (by positivity)
    _ = 12 / 2 ^ 70 := by
        have h : (2 : ℝ) ^ (70 + (512 + 7610)) = 2 ^ 70 * (2 ^ 512 * 2 ^ 7610) := by
          rw [pow_add, pow_add]
        simp only [Nat.reduceAdd] at h
        unfold digitPairs
        rw [h]
        field_simp


variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (I : PrefixFamily hW hMR hFour A)

theorem pre_prices (F : Family hW hMR hFour A) (L : ℕ) (β : PaperAtom Blk) :
    symTotal (F.comparison.π L) (.inl β) = (F.pre β).sprice (paperSelAt (paperAtomMap blockMap) decay β) ∧
    skewTotal (F.comparison.π L) (.inl β) = (F.pre β).aprice (paperSelAt (paperAtomMap blockMap) decay β) :=
  ⟨rfl, rfl⟩

/-- The two clique prices before summing the eligible coordinates. -/
theorem clique_prices (L : ℕ) (q : PrefixCoord) :
    symTotal (I.toFamily.comparison.π L) (.inl (.inl q)) =
      PaperClique.symWeight blockMap q I.sixQueries * paperSelAt (paperAtomMap blockMap) decay (.inl q) ∧
    skewTotal (I.toFamily.comparison.π L) (.inl (.inl q)) =
      PaperClique.skewWeight q I.sixQueries * paperSelAt (paperAtomMap blockMap) decay (.inl q) := by
  obtain ⟨hs,ha⟩ := pre_prices I.toFamily L (.inl q)
  rw [hs,ha]
  have ident : I.toFamily.pre (.inl q) = chosenCliqueAtom hW hMR hFour A I.sixQueries q := rfl
  rw [ident]
  exact PaperClique.chosen_prices_congrLam blockMap q I.sixQueries _
    (paperLam_inl hW (spec A hW) (TailCorrCore.tailInputsCorr hW hMR hFour) firstInputs q).symm

/-- Both signs together fit the same reserve used in the matching estimate. -/
theorem clique_combined_total (L : ℕ) :
    ∑ q : PrefixCoord, (symTotal (I.toFamily.comparison.π L) (.inl (.inl q)) +
      skewTotal (I.toFamily.comparison.π L) (.inl (.inl q))) ≤ 12 / 2 ^ 70 := by
  simp_rw [fun q => (clique_prices I L q).1, fun q => (clique_prices I L q).2, ←add_mul]
  exact cliqueSum_le _ (fun q => PaperClique.weights_le blockMap q I.sixQueries)

theorem clique_total (L : ℕ) :
    ∑ q : PrefixCoord, symTotal (I.toFamily.comparison.π L) (.inl (.inl q)) ≤ 12 / 2 ^ 70 := by
  simp_rw [fun q => (clique_prices I L q).1]
  exact cliqueSum_le _ (fun q => (le_add_of_nonneg_right (PaperClique.weights_nonneg blockMap q I.sixQueries).2).trans
    (PaperClique.weights_le blockMap q I.sixQueries))

/-- The reflection-closed construction has zero skew price. -/
noncomputable def skewReserve (six : Bool) : ℝ := if six then 12/2^70 else 0

theorem clique_skew_total (L : ℕ) :
    ∑ q : PrefixCoord, skewTotal (I.toFamily.comparison.π L) (.inl (.inl q)) ≤ skewReserve I.sixQueries := by
  simp_rw [fun q => (clique_prices I L q).2]
  cases h : I.sixQueries with
  | false => simp [PaperClique.skewWeight,skewReserve]
  | true =>
    exact cliqueSum_le _ (fun q => (le_add_of_nonneg_left (PaperClique.weights_nonneg blockMap q true).1).trans
      (PaperClique.weights_le blockMap q true))

/-- A second copy of the unweighted tail still fits comfortably in the common padding. -/
theorem clique_tail_padding :
    12 / 2 ^ 70 + 2 * (MainFinalF1c.tailStTC + MainFinalF1c.tailAtTC) < (1 : ℝ) / 10 ^ 12 := by
  rw [MainFinalF1c.tailTC_eq]
  norm_num

end Sarkozy.RecordInduction.Selected.Repair
