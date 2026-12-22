module

public import Supplement.PhysicalSharpChild
public import Supplement.SharpSquareAverage

/-! Read the frozen parent and child energies on the same full CRT
residue space as the fibrewise density comparison. -/

@[expose] public section

open Finset
open scoped Topology Classical

namespace Sarkozy.RecordInduction.BlockClosing

open Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.Comparison Sarkozy.DensityFibre
  Sarkozy.DensityUpgrade Sarkozy.EnvelopeEnergiesPaper Sarkozy.EnvelopeInputsBlock
  Sarkozy.FirstStagePaper Sarkozy.GramBracketPaper Sarkozy.PartVLaws Sarkozy.Functional
  Sarkozy.FourierArithmetic Sarkozy.Structured Sarkozy.PaperFrame

variable {Bk : Type} [Fintype Bk] [DecidableEq Bk] {blockOf : PaperJ0 → Bk}
  {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle}
  {spec : ∀ b, PaperBlockSpec blockOf b} {In : FirstStageInputs blockOf}
  {Gi : GramInputs blockOf spec}

variable (F : PhysicalRecords hW hMR hFour spec In Gi)
local notation "D" => F.toData
local notation "m" => crtModuli paperM0 (paperAtomMap blockOf) paperTail

noncomputable def sharpParentAt (L : ℕ) (A : Finset ℤ) (f : ∀ b, CPiece D L b)
    (x : ResidueSpace (m L)) : ℝ :=
  referenceEnergy (sharpModelLaw F L) fun y =>
    unchangedInput (m L) (paperCutoff (blockScale * L)) A L
      (coordinateFreeze (m L) (termAtoms D L f) x y)

noncomputable def sharpModelAt (L : ℕ) (A : Finset ℤ) (f : ∀ b, CPiece D L b)
    (x : ResidueSpace (m L)) : ℝ :=
  let Es := termAtoms D L f
  let M := blockScale * L
  referenceEnergy (sharpModelLaw F L) (fun y => (squareStepModel (m L) Es x (0 : ZMod 1)
    A (Icc 1 (M : ℤ)) 0 M (stepR (m L) Es 1) (blockScale * stepEll (m L) Es 1 M)
    (sharpChildCutoff F L f) y).re)

noncomputable def sharpLabelsOf (L : ℕ) (f : ∀ b, CPiece D L b) (x : ResidueSpace (m L)) :=
  sharpResidueEquiv F L f (fun b => x b.1)

theorem sharpModelAt_eq (L : ℕ) (A : Finset ℤ) (f : ∀ b, CPiece D L b) (x : ResidueSpace (m L)) :
    sharpModelAt F L A f x =
      sharpSquareEnergy F L A f (sharpChildCutoff F L f) (sharpLabelsOf F L f x) := by
  let Es := termAtoms D L f
  let z := sharpRepresentative F L f (sharpLabelsOf F L f x)
  have same (b) (hb : b ∈ Es) : z b = x b := by
    change b ∈ termAtoms D L f at hb
    simp [z,sharpRepresentative,sharpLabelsOf,hb]
  have res : stepResidues (m L) Es x (0 : ZMod 1) (stepR (m L) Es 1) 0 =
      stepResidues (m L) Es z (0 : ZMod 1) (stepR (m L) Es 1) 0 := by
    unfold stepResidues
    apply Finset.filter_congr
    intro i _
    unfold InFibre
    constructor <;> rintro ⟨h,hh⟩ <;> refine ⟨h,fun b hb => ?_⟩
    · rw [same b hb]; exact hh b hb
    · rw [← same b hb]; exact hh b hb
  unfold sharpModelAt sharpSquareEnergy
  simp only [squareStepModel]
  rw [res]

theorem sharpParentAt_eq (L : ℕ) (A : Finset ℤ) (f : ∀ b, CPiece D L b) (x : ResidueSpace (m L)) :
    sharpParentAt F L A f x =
      fibreEnergy D L A f (sharpLabelsOf F L f x).1 (sharpLabelsOf F L f x).2 := by
  let Es := termAtoms D L f
  classical
  let h₀ : Pairwise fun i j => (paperM0 i).Coprime (paperM0 j) := prefix_pairwise (paper_pairwise L)
  let (b : BlockFrame.BlockAtom (PartVLaws.PaperAtom Bk) PaperJt L) :
      Fintype (BlockLabel paperM0 (paperAtomMap blockOf) paperTail L b) :=
    blockLabelFintype paperM0 (paperAtomMap blockOf) paperTail L b
  let μ : ∀ b, FiniteLaw (Slot → BlockLabel paperM0 (paperAtomMap blockOf) paperTail L b) := blockRefLaw (paperAtomMap blockOf) paperTail F.toData.R.μ₀ F.toData.R.μp L
  let e := crtLabelEquiv (paperAtomMap blockOf) h₀ L (p := paperTail)
  let z := sharpLabelsOf F L f x
  let g := fun w => blockLift paperM0 (paperAtomMap blockOf) paperTail L A
    (joinLabels Es (joinLabels (termSharp D L f) z.1 z.2) w)
  let gfull := fun y => g (restLabel Es y)
  have eq (y : ResidueSpace (m L)) :
      gfull (e y) = unchangedInput (m L) (paperCutoff (blockScale*L)) A L
        (coordinateFreeze (m L) Es x y) := by
    rw [← blockLift_crtLabel (paperAtomMap blockOf) L (paper_pairwise L)]
    apply congrArg (blockLift paperM0 (paperAtomMap blockOf) paperTail L A)
    funext b
    by_cases h : b ∈ Es
    · rw [joinLabels_mem Es _ _ ⟨b,h⟩]
      change (if hs : (⟨b,h⟩ : {b // b ∈ Es}) ∈ termSharp D L f then z.1 ⟨⟨b,h⟩,hs⟩ else z.2 ⟨⟨b,h⟩,hs⟩) =
        crtAtomEquiv (paperAtomMap blockOf) h₀ L b (if b ∈ Es then x b else y b)
      rw [ite_eq_left h]
      split <;> rfl
    · rw [joinLabels_not_mem Es _ _ ⟨b,h⟩]
      change _ = crtAtomEquiv (paperAtomMap blockOf) h₀ L b (if b ∈ Es then x b else y b)
      rw [ite_eq_right h]
      rfl
  have restrict := expect_tensor_restrict Es μ (fun a => ∏ v, g (a v))
  refine Eq.trans ?_ restrict
  rw [FiniteLaw.expect_eq_signedIntegral, FiniteLaw.signedIntegral_tensor]
  have factors : (fun b => signedIntegral (μ b).weight) = blockRefLaws paperM0 (paperAtomMap blockOf) paperTail F.toData.R.μ₀ F.toData.R.μp L := by
    funext b
    exact (blockRefLaws_eq ..).symm
  rw [factors]
  change _ = multilinearIntegral (tensorLaw (blockRefLaws paperM0 (paperAtomMap blockOf) paperTail F.toData.R.μ₀ F.toData.R.μp L)) (fun _ => gfull)
  rw [multilinearIntegral_crt (paperAtomMap blockOf) h₀ L]
  rw [show crtLaws (paperAtomMap blockOf) h₀ L (blockRefLaws paperM0 (paperAtomMap blockOf) paperTail F.toData.R.μ₀ F.toData.R.μp L) = _ from funext (crtLaws_blockRefLaws (paperAtomMap blockOf) paperTail h₀ F.toData.R.μ₀ F.toData.R.μp L)]
  rw [← FiniteLaw.signedIntegral_tensor]
  change _ = multilinearIntegral _ (fun _ y => gfull (e y))
  simp_rw [eq]
  rfl

/-- Integrating the absolute difference over the full residue space gives
exactly the mean on the physical sharp and spectator labels. -/
theorem sharpSquareMean_eq (L : ℕ) (A : Finset ℤ) (f : ∀ b, CPiece D L b) :
    (FiniteLaw.uniform (ResidueSpace (m L))).expect (fun x =>
      |sharpParentAt F L A f x - sharpModelAt F L A f x|) =
    fibreModelError D L A f (sharpSquareEnergy F L A f (sharpChildCutoff F L f)) := by
  unfold fibreModelError
  rw [← sharpLabels_uniform_average]
  simp_rw [sharpParentAt_eq, sharpModelAt_eq]
  rfl

end Sarkozy.RecordInduction.BlockClosing
