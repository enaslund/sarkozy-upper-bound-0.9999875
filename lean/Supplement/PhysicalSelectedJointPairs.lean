module

public import Supplement.PhysicalSelectedJointFold

/-! In the fold-pair family of §24a each physical orientation is restored to the
reserved diagonal. Dividing the common budget among the eligible pairs is valid before
integrating any signed test against its positive outside law. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.PartVRecords
  Sarkozy.MiddleRecords Sarkozy.MiddleComparison Sarkozy.SignedComponents Sarkozy.ClassData
  Sarkozy.BlockSpecPaper Sarkozy.CancellationSteps Sarkozy.MainAnchor Sarkozy.FirstStagePaper
  Sarkozy.PaperNumbers Sarkozy.MiddleRefinement Sarkozy.RecordInduction.Production Sarkozy.TheoremC
  Sarkozy.Allocation Sarkozy.RecordExpansion Sarkozy.FiveType Sarkozy.EnvelopeSteps

noncomputable def restoredFold (b : Blk) (i : Fin 33) (hne : MiddleNonempty (primes b)) :
    SlotMeasure (BlockLabel (primes b)) :=
  let D := jointFrame b i hne
  ((2*(matchingResources b i hne).1)/(hStar:ℝ)) •
    ∑ j : Fin 2,env D.F (true,⟨.D,foldPat j⟩)

private theorem site_fold_price (b : Blk) (i : Fin 33) (hn : MiddleNonempty (primes b)) :
    let D := jointFrame b i hn
    2*(matchingResources b i hn).1 ≤ D.P⁻¹*(D.W.v .D*D.r^2) := by
  intro D
  have hw : 0 < D.W.w .D := by
    change 0 < ((CompletionData.record i).wD:ℝ)
    exact_mod_cast (pieceResourceGates i).1
  have hv : 2*D.W.w .D ≤ D.W.v .D := by
    apply (le_div_iff₀ hw).mp
    have h := (Rat.cast_le (K:=ℝ)).mpr (pieceResourceGates i).2.1
    push_cast at h
    exact h
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv (sq_nonneg D.r))
    (inv_nonneg.mpr D.P_pos.le)
  change 2*(D.P⁻¹*(D.W.w .D*D.r^2)) ≤ _
  convert h using 1
  ring

theorem jointFoldRestore {b : Blk} {i : Fin 33} (hs : blockSite b = .inl i) (hne : MiddleNonempty (primes b)) :
    let D := jointFrame b i hne
    reservedCut.Positive (restoredFold b i hne) ∧ reservedCut.Below (restoredFold b i hne) (D.P⁻¹ • D.Ffold) := by
  intro D
  let α := (matchingResources b i hne).1
  let v := D.P⁻¹*(D.W.v .D*D.r^2)
  let G (k : Fin 2) := env D.F (true,⟨.D,foldPat k⟩)
  let D₁ (k : Fin 2) := D.diag .D (foldPat k)
  have hd (k : Fin 2) : TheoremC.IsDiagonalAt reservedCut (G k) := by
    dsimp only [G]
    rw [middle_diagonal_eq]
    exact isDiagonalAt_emit _ _ _ (fun _ => rfl)
  have hn (k : Fin 2) : IsNonneg (G k) := by
    dsimp only [G]
    rw [middle_diagonal_eq]
    exact isNonneg_law _
  have hα := (jointMatchingRatio hs hne ((root i).law _ hne)).1
  have hH : (0:ℝ) < (hStar:ℝ) := by norm_num [hStar]
  have hc : 0 ≤ 2*α/(hStar:ℝ) := div_nonneg (mul_nonneg (by norm_num) hα.le) hH.le
  have hp := site_fold_price b i hne
  constructor
  · exact (ReflectionCut.Positive.sum _ fun k _ => EnvelopesPaper.positive_of_nonneg_diagonal (hn k) (hd k)).smul hc
  · have hsite (k : Fin 2) : reservedCut.Below ((2*α/(hStar:ℝ)) • G k) (v • D₁ k) := by
      apply jointBelow_of_diagonal (diagonal_smul (hd k) _) (diagonal_smul (D.diag_diagonal .D (foldPat k)) _)
      intro f hf
      change (2*α/(hStar:ℝ))*(G k f) ≤ v*(D₁ k f)
      have hcomp : G k f ≤ (hStar:ℝ)*(D₁ k f) := by
        have h := jointCompanion hs hne ((root i).law _ hne) k f hf
        dsimp only at h
        rw [FiniteLaw.expect_eq_signedIntegral,FiniteLaw.expect_eq_signedIntegral] at h
        dsimp only [G,D₁]
        rw [middle_diagonal_eq]
        exact h
      calc _ ≤ (2*α/(hStar:ℝ))*((hStar:ℝ)*(D₁ k f)) := mul_le_mul_of_nonneg_left hcomp hc
           _ = (2*α)*(D₁ k f) := by field_simp
           _ ≤ _ := mul_le_mul_of_nonneg_right hp (D.diag_nonneg .D (foldPat k) f hf)
    have hsum := ReflectionCut.Positive.sum univ fun k _ => hsite k
    have he : D.P⁻¹ • D.Ffold = ∑ k : Fin 2,v • D₁ k := by
      rw [Fin.sum_univ_two,←smul_add]
      change D.P⁻¹ • ((D.W.v .D*D.r^2) • _) = _
      rw [smul_smul]
      rfl
    rw [he]
    change reservedCut.Positive (_ - (2*α/(hStar:ℝ)) • ∑ k,G k)
    rw [Finset.smul_sum,←sum_sub_distrib]
    exact hsum

private theorem joint_le {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (c : ReflectionCut Slot) {A B : SlotMeasure X} {O : SlotMeasure Y} (h : c.Below A B) (hO : c.Positive O)
    (F : (∀ b,pairFam X Y b) → ℝ) : jointEnergy A O F ≤ jointEnergy B O F := by
  have hh := jointEnergyL_nonneg c hO F h
  rw [map_sub] at hh
  exact sub_nonneg.mp hh

/-- For each eligible pair the factor on each selected fold is exactly
`2α/H*`. The sum over pairs is bounded by the number of pairs times the
original term, as required for its simultaneous allocation. -/
theorem jointFoldPairCredit {J Y : Type} [Fintype J] [DecidableEq J] [Fintype Y] [DecidableEq Y]
    (A : LocalInputs) (b : J → Blk) (i : J → Fin 33) (hs : ∀ j,blockSite (b j) = .inl (i j))
    (hne : ∀ j,MiddleNonempty (primes (b j))) (O : SlotMeasure Y)
    (hOι : reservedCut.Positive O) (hOθ : (firstChamberCut 0).Positive O)
    (G : (∀ u,pairFam (∀ j,BlockLabel (primes (b j))) Y u) → ℝ) :
    let D := fun j => jointFrame (b j) (i j) (hne j)
    let E := fun j => (D j).P⁻¹ • ((D j).Eadd+(D j).Gpol)
    let R := fun j => restoredFold (b j) (i j) (hne j)
    let pairs := (univ : Finset J).powersetCard 2
    (∑ t ∈ pairs,jointEnergy (tensorLaw fun j => if j ∈ t then R j else E j) O G) ≤
      (pairs.card:ℝ)*jointEnergy (tensorLaw E) O G := by
  intro D E R pairs
  let F := fun j => (D j).P⁻¹ • (D j).Ffold
  have pol j := jointFoldPolarSite A (hs j) (hne j)
  have pos j : (firstChamberCut 0).Positive (E j) :=
    (ReflectionCut.bracket_of_add_sub_positive (pol j).1 (pol j).2).left_positive
  have res j := jointFoldRestore (hs j) (hne j)
  have Epos j : reservedCut.Positive (E j) := by
    have hr : 3 < (D j).b := by
      change 3 < (blockLeast (b j):ℝ)
      exact_mod_cast (by have h := two_pow_24_le_blockLeast (b j); omega : 3 < blockLeast (b j))
    have hf := pieceInputs_nonneg (i j)
    have hn := (D j).records_nonneg (add_nonneg hf.2.2.1 hf.2.2.2.2.1) hr
    have hd := (D j).records_diagonal
    exact (EnvelopesPaper.positive_of_nonneg_diagonal (nonneg_add hn.2.2.1 hn.2.2.2.1)
      (diagonal_add hd.2.2.1 hd.2.2.2.1)).smul (inv_nonneg.mpr (D j).P_pos.le)
  have one (t : Finset J) :
      jointEnergy (tensorLaw fun j => if j ∈ t then R j else E j) O G ≤ jointEnergy (tensorLaw E) O G := by
    let sel := fun j => if j ∈ t then F j else E j
    have h₁ : reservedCut.Below (tensorLaw fun j => if j ∈ t then R j else E j) (tensorLaw sel) := by
      apply below_tensorLaw
      · intro j; split_ifs
        · exact (res j).1
        · exact Epos j
      · intro j
        dsimp only [sel]
        split_ifs
        · exact (res j).2
        · exact below_refl _ _
    have h₂ : (firstChamberCut 0).Below (tensorLaw sel) (tensorLaw E) := by
      apply (add_sub_positive_tensorLaw (A := E) (Bm := sel) ?_ ?_).2
      · intro j
        dsimp only [sel]
        split_ifs
        · exact (pol j).1
        · exact (pos j).add (pos j)
      · intro j
        dsimp only [sel]
        split_ifs
        · exact (pol j).2
        · rw [sub_self]; exact positive_zero _
    exact (joint_le _ h₁ hOι G).trans (joint_le _ h₂ hOθ G)
  exact (sum_le_sum fun t _ => one t).trans_eq (by rw [sum_const,nsmul_eq_mul])

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
