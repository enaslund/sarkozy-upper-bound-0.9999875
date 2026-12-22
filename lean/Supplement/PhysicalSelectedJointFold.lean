module

public import Supplement.PhysicalSelectedJointTensor
public import Sarkozy.EnvelopeSteps.JointEnergy

/-! The fold family in the middle mean allocation. The first chamber polarization and
the reserved-diagonal density comparison use different cuts. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.PartVRecords
  Sarkozy.MiddleRecords Sarkozy.MiddleComparison Sarkozy.SignedComponents Sarkozy.ClassData
  Sarkozy.BlockSpecPaper Sarkozy.CancellationSteps Sarkozy.MainAnchor Sarkozy.FirstStagePaper
  Sarkozy.PaperNumbers Sarkozy.MiddleRefinement Sarkozy.RecordInduction.Production Sarkozy.TheoremC
  Sarkozy.Allocation Sarkozy.RecordExpansion Sarkozy.FiveType Sarkozy.EnvelopeSteps Sarkozy.MeanCredit2

/-- Positive pointwise domination on the reserved diagonal is an order at the cut,
so it can be tested against signed functions and positive outside laws. -/
theorem jointBelow_of_diagonal {X : Type} [Fintype X] [DecidableEq X] {A B : SlotMeasure X}
    (hA : TheoremC.IsDiagonalAt reservedCut A) (hB : TheoremC.IsDiagonalAt reservedCut B)
    (h : ∀ f, (∀ z, 0 ≤ f z) → A f ≤ B f) : reservedCut.Below A B := by
  apply EnvelopesPaper.positive_of_nonneg_diagonal (fun f hf => sub_nonneg.mpr (h f hf))
  intro z hz v
  have he : lawDensity (B-A) z = lawDensity B z - lawDensity A z := rfl
  rw [he] at hz
  by_cases h₀ : lawDensity A z = 0
  · rw [h₀,sub_zero] at hz
    exact hB z hz v
  · exact hA z h₀ v

private theorem emitted_diagonal {X : Type} [Fintype X] [DecidableEq X] (F : MiddleFieldLaws X)
    (w : Bool) (t : PType) (k : t.Pat) :
    TheoremC.IsDiagonalAt reservedCut (signedIntegral (middleDiagonal F (w,⟨t,k⟩)).weight) := by
  cases w <;> exact isDiagonalAt_emit _ _ _ (fun _ => rfl)

/-- A side's added fold diagonal dominates the allocated fraction of the actual folded
two-layer law in each orientation. -/
theorem jointFoldK_below {b : Blk} {i : Fin 33} (hs : blockSite b = .inl i)
    (hne : MiddleNonempty (primes b)) (C : FoldComponents (primes b) hne) (k : Fin 2) :
    let D := jointFrame b i hne
    let R := jointReplacements b i hne C
    let α := (matchingResources b i hne).1
    reservedCut.Below (((sigmaQ:ℝ)*α) • env D.F (true,⟨.D,foldPat k⟩))
      (sideCoefL D R (side i) (side i) (.inl k) • sideRec D (.inl k)) := by
  intro D R α
  have ha := emitted_diagonal D.F true .D (foldPat k)
  rw [middle_diagonal_eq]
  apply jointBelow_of_diagonal (diagonal_smul ha _) (diagonal_smul (D.diag_diagonal .D (foldPat k)) _)
  intro f hf
  let r := 1/√(blockLeast b:ℝ)
  have h := jointFoldReserve hs hne ((root i).law _ hne) k f hf
  have hh := mul_le_mul_of_nonneg_left h (mul_nonneg (inv_nonneg.mpr D.P_pos.le) (sq_nonneg r))
  have hk : sideCoefL D R (side i) (side i) (.inl k) = D.P⁻¹*r^2*(D.W.w .D*side i-D.W.v .D) := by
    fin_cases k <;> rfl
  rw [hk]
  change ((sigmaQ:ℝ)*α)*signedIntegral _ f ≤ _ * D.diag .D (foldPat k) f
  have he : D.diag .D (foldPat k) f = (middleDiagonal D.F (false,⟨.D,foldPat k⟩)).expect f := by
    rw [FiniteLaw.expect_eq_signedIntegral]; rfl
  rw [he,←FiniteLaw.expect_eq_signedIntegral]
  change (sigmaQ:ℝ)*(D.P⁻¹*(D.W.w .D*r^2))*_ ≤ _*_
  change (D.P⁻¹*r^2)*((sigmaQ:ℝ)*D.W.w .D*_) ≤ (D.P⁻¹*r^2)*((D.W.w .D*side i-D.W.v .D)*_) at hh
  change (D.P⁻¹*r^2)*((sigmaQ:ℝ)*D.W.w .D*(middleDiagonal D.F (true,⟨.D,foldPat k⟩)).expect f) ≤
    (D.P⁻¹*r^2)*((D.W.w .D*side i-D.W.v .D)*(middleDiagonal D.F (false,⟨.D,foldPat k⟩)).expect f) at hh
  convert hh using 1 <;> ring

/-- The outside filling inequality as a reserved-cut order on the physical H, E and G records. -/
theorem jointOutside_below {b : Blk} {i : Fin 33} (hs : blockSite b = .inl i) (hne : MiddleNonempty (primes b)) :
    let D := jointFrame b i hne
    reservedCut.Below (D.P⁻¹ • D.Hdiag) ((rhoHq:ℝ) • D.P⁻¹ • (D.Eadd+D.Gpol)) := by
  intro D
  have hd := D.records_diagonal
  apply jointBelow_of_diagonal (diagonal_smul hd.2.2.2.2.1 _)
    (diagonal_smul (diagonal_smul (diagonal_add hd.2.2.1 hd.2.2.2.1) _) _)
  exact fun f hf => jointOutsideCorrection hs hne ((root i).law _ hne) f hf

private theorem polarized_frame {X : Type} [Fintype X] [DecidableEq X] (D : FrameData X)
    (h₁ : DatumHyp (D.F.one .E) (D.F.one .F) (D.F.one .L))
    (hrows : RowBounds (fieldDatum h₁) D.I.f₁ D.I.h₁ D.r) :
    (firstChamberCut 0).Positive (D.Eadd+D.Gpol+D.Ffold) ∧
    (firstChamberCut 0).Positive (D.Eadd+D.Gpol-D.Ffold) := by
  refine ⟨?_,D.Eadd_Gpol_sub_Ffold_positive h₁ hrows⟩
  let Φ := fieldDatum h₁
  let ε := (D.I.f₁+D.I.h₁)*D.r
  have hp := (Φ.polarization_b (eF := D.I.f₁*D.r) (eE := D.I.h₁*D.r)
    (ε := ε) (fun z hz => (hrows z hz).1) (fun z hz => (hrows z hz).2) (by dsimp [ε]; linarith)).2
  change (chamberCut 0).Positive (Φ.QE ε - -Φ.QF) at hp
  rw [sub_neg_eq_add] at hp
  have hpush := (pushL_firstCut_positive (fun y _ => y 0) _ 0 hp).smul (D.coef2_nonneg .D)
  have he : D.Eadd+D.Gpol+D.Ffold = (D.W.v .D*D.r^2) • pushL (Φ.QE ε+Φ.QF) toSlot₁ := by
    apply LinearMap.ext
    intro f
    simp only [FrameData.Eadd,FrameData.Gpol,FrameData.Ge,FrameData.Go,FrameData.Ffold,
      LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,D.diag_S_eq h₁,D.diag_D_eq h₁,D.diag_R_eq h₁,
      pushL_apply,Datum.QE,Datum.QF,Φ,ε]
    ring
  rw [he]
  exact hpush

/-- Both signs of the one-layer order at the first chamber cut of an actual middle block. -/
theorem jointFoldPolarSite (A : LocalInputs) {b : Blk} {i : Fin 33} (hs : blockSite b = .inl i)
    (hne : MiddleNonempty (primes b)) :
    let D := jointFrame b i hne
    let E := D.P⁻¹ • (D.Eadd+D.Gpol)
    let F := D.P⁻¹ • D.Ffold
    (firstChamberCut 0).Positive (E+F) ∧ (firstChamberCut 0).Positive (E-F) := by
  intro D E F
  have hr := (Sarkozy.RecordInduction.Selected.rows A b i hs hne (root i)).2
  rw [MainFinal.blockScale_eq_inv_sqrt] at hr
  have hp := polarized_frame D (middleBlock_datumHyp₁ _ hne) hr
  constructor
  · dsimp only [E,F]
    rw [←smul_add]
    exact hp.1.smul (inv_nonneg.mpr D.P_pos.le)
  · dsimp only [E,F]
    convert hp.2.smul (inv_nonneg.mpr D.P_pos.le) using 1
    module

/-- Family (i) admits its full tensor polarization in the physical first chamber cut on
every set of marked middle blocks. -/
theorem jointFoldPolarization {J : Type} [Fintype J] [DecidableEq J] (A : LocalInputs) (b : J → Blk)
    (i : J → Fin 33) (hs : ∀ j,blockSite (b j) = .inl (i j)) (hne : ∀ j, MiddleNonempty (primes (b j))) :
    let D := fun j => jointFrame (b j) (i j) (hne j)
    let E := fun j => (D j).P⁻¹ • ((D j).Eadd+(D j).Gpol)
    let F := fun j => (D j).P⁻¹ • (D j).Ffold
    (firstChamberCut 0).Positive (tensorLaw E + tensorLaw F) ∧
      (firstChamberCut 0).Positive (tensorLaw E - tensorLaw F) := by
  intro D E F
  exact add_sub_positive_tensorLaw
    (fun j => (jointFoldPolarSite A (hs j) (hne j)).1) (fun j => (jointFoldPolarSite A (hs j) (hne j)).2)

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
