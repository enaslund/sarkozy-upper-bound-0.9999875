module

public import Supplement.PhysicalSelectedJointFold
public import Supplement.PhysicalSelectedJointVarianceWords

/-! Recover the two physical folded and two physical matching couplings from the
one-site mean increment with every other atom at its reference law. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.PartVRecords
  Sarkozy.MiddleRecords Sarkozy.MiddleComparison Sarkozy.SignedComponents Sarkozy.ClassData
  Sarkozy.BlockSpecPaper Sarkozy.CancellationSteps Sarkozy.MainAnchor Sarkozy.FirstStagePaper
  Sarkozy.PaperNumbers Sarkozy.MiddleRefinement Sarkozy.RecordInduction.Production Sarkozy.TheoremC
  Sarkozy.RecordExpansion Sarkozy.OpsVariance Sarkozy.Variance Sarkozy.SignedDecomp

noncomputable abbrev oldFold (b : Blk) (i : Fin 33) (hn : MiddleNonempty (primes b)) (j : Fin 2) :=
  signedIntegral (midComponent (jointFrame b i hn).F (true,⟨.D,foldPat j⟩)).weight

noncomputable abbrev oldMatching (b : Blk) (i : Fin 33) (hn : MiddleNonempty (primes b)) (j : Fin 2) :=
  signedIntegral (midComponent (jointFrame b i hn).F (true,⟨.S,j⟩)).weight

theorem oldFold_below_companion {b : Blk} {i : Fin 33} (hs : blockSite b = .inl i)
    (hn : MiddleNonempty (primes b)) (j : Fin 2) :
    reservedCut.Below (oldFold b i hn j) ((hX i:ℝ) • (jointFrame b i hn).diag .D (foldPat j)) := by
  let D := jointFrame b i hn
  let w := blockFold (primes b) hn (PType.pat .D (foldPat j))
  have hb : reservedCut.Below (oldFold b i hn j) (env D.F (true,⟨.D,foldPat j⟩)) :=
    (diag_pm_of_weight reservedCut w.nonneg rfl (blockFold_minus _ hn _) (blockFold_symm _ hn _)).2
  apply hb.trans
  rw [middle_diagonal_eq]
  apply jointBelow_of_diagonal (isDiagonalAt_emit _ _ _ (fun _ => rfl))
    (diagonal_smul (D.diag_diagonal .D (foldPat j)) _)
  intro f hf
  have he := jointCompanionPiece hs hn ((root i).law _ hn) j f hf
  dsimp only at he
  rw [FiniteLaw.expect_eq_signedIntegral,FiniteLaw.expect_eq_signedIntegral] at he
  exact he

theorem oldMatching_below_side (b : Blk) (i : Fin 33) (hn : MiddleNonempty (primes b)) (j : Fin 2) :
    reservedCut.Below (oldMatching b i hn j) (sideRec (jointFrame b i hn) (.inr j)) := by
  let rootLaw := (root i).law (primes b) hn
  let w := blockMatch (primes b) hn rootLaw j
  exact (diag_pm_of_weight reservedCut w.nonneg rfl (blockMatch_minus _ hn rootLaw j)
    (blockMatch_symm _ hn rootLaw j)).2

private theorem eval_le {X : Type} [Fintype X] {c : ReflectionCut Slot}
    (Y : SlotMeasure X →ₗ[ℝ] ℝ) (hy : ∀ K,c.Positive K → 0 ≤ Y K)
    {M N : SlotMeasure X} (h : c.Below M N) : Y M ≤ Y N := by
  have he := hy _ h
  rw [map_sub] at he
  exact sub_nonneg.mp he

set_option maxHeartbeats 0 in
private theorem pieceDensity_pos : ∀ i : Fin 33, 0 < hX i := by decide +kernel

/-- The single-site credit contributed by the two polarized folds, their side
companions, and the two matching envelopes, before the scalar restorations. -/
noncomputable def restoredOneBlock (b : Blk) (i : Fin 33) (hn : MiddleNonempty (primes b))
    (C : FoldComponents (primes b) hn) : SlotMeasure (BlockLabel (primes b)) :=
  let D := jointFrame b i hn
  let k := sideCoefL D (jointReplacements b i hn C) (side i) (side i)
  let v := D.P⁻¹*(D.W.v .D*D.r^2)
  ∑ j : Fin 2,((v+k (.inl j))/(hX i:ℝ)) • oldFold b i hn j +
    ∑ j : Fin 2,k (.inr j) • oldMatching b i hn j

noncomputable def oneBlockIncrement (b : Blk) (i : Fin 33) (hn : MiddleNonempty (primes b))
    (C : FoldComponents (primes b) hn) : SlotMeasure (BlockLabel (primes b)) :=
  let D := jointFrame b i hn
  let k := sideCoefL D (jointReplacements b i hn C) (side i) (side i)
  D.P⁻¹ • (D.Eadd+D.Gpol) + ∑ s : SideIdx,k s • sideRec D s

theorem eval_restoredOneBlock (A : LocalInputs) {b : Blk} {i : Fin 33} (hs : blockSite b = .inl i)
    (hn : MiddleNonempty (primes b)) (C : FoldComponents (primes b) hn)
    (Y : SlotMeasure (BlockLabel (primes b)) →ₗ[ℝ] ℝ)
    (hι : ∀ K,reservedCut.Positive K → 0 ≤ Y K) (hθ : ∀ K,(firstChamberCut 0).Positive K → 0 ≤ Y K) :
    Y (restoredOneBlock b i hn C) ≤ Y (oneBlockIncrement b i hn C) := by
  let D := jointFrame b i hn
  let R := jointReplacements b i hn C
  let k := sideCoefL D R (side i) (side i)
  let v := D.P⁻¹*(D.W.v .D*D.r^2)
  let Fold (j : Fin 2) := sideRec D (.inl j)
  let Match (j : Fin 2) := sideRec D (.inr j)
  have hk (s) : 0 ≤ k s := sideCoefL_nonneg D R (side_nonneg i) (side_nonneg i) s
  have hv : 0 ≤ v := mul_nonneg (inv_nonneg.mpr D.P_pos.le) (mul_nonneg (D.W.v_nonneg _) (sq_nonneg _))
  have hpos : (0:ℝ) < (hX i:ℝ) := by exact_mod_cast pieceDensity_pos i
  have hFold (j : Fin 2) : Y (oldFold b i hn j) ≤ (hX i:ℝ)*Y (Fold j) := by
    have h := eval_le Y hι (oldFold_below_companion hs hn j)
    change Y (oldFold b i hn j) ≤ (hX i:ℝ)*Y (D.diag .D (foldPat j))
    simpa only [map_smul,smul_eq_mul] using h
  have hF (j : Fin 2) : ((v+k (.inl j))/(hX i:ℝ))*Y (oldFold b i hn j) ≤
      v*Y (Fold j) + k (.inl j)*Y (Fold j) := by
    have h := mul_le_mul_of_nonneg_left (hFold j) (div_nonneg (add_nonneg hv (hk (.inl j))) hpos.le)
    exact h.trans_eq (by field_simp)
  have hM (j : Fin 2) : k (.inr j)*Y (oldMatching b i hn j) ≤ k (.inr j)*Y (Match j) :=
    mul_le_mul_of_nonneg_left (eval_le Y hι (oldMatching_below_side b i hn j)) (hk (.inr j))
  have hPol := eval_le Y hθ (jointFoldPolarSite A hs hn).2
  have he : D.P⁻¹ • D.Ffold = ∑ j : Fin 2,v • Fold j := by
    rw [Fin.sum_univ_two,←smul_add]
    change D.P⁻¹ • ((D.W.v .D*D.r^2) • _) = _
    rw [smul_smul]
    rfl
  change Y (D.P⁻¹ • D.Ffold) ≤ Y (D.P⁻¹ • (D.Eadd+D.Gpol)) at hPol
  rw [he,map_sum] at hPol
  simp only [map_smul,smul_eq_mul] at hPol
  have hfs := sum_le_sum fun (j : Fin 2) (_ : j ∈ univ) => hF j
  have hms := sum_le_sum fun (j : Fin 2) (_ : j ∈ univ) => hM j
  rw [sum_add_distrib] at hfs
  change Y ((∑ j : Fin 2,_ • oldFold b i hn j) + ∑ j : Fin 2,_ • oldMatching b i hn j) ≤
    Y (D.P⁻¹ • (D.Eadd+D.Gpol)+∑ s : SideIdx,k s • sideRec D s)
  rw [map_add,map_add,Fintype.sum_sum_type]
  simp only [map_sum,map_add,map_smul,smul_eq_mul]
  rw [map_add] at hPol
  have combine {a b c e x y : ℝ} (ha : a ≤ c+x) (hb : b ≤ y) (hc : c ≤ e) :
      a+b ≤ e+(x+y) := by linarith only [ha,hb,hc]
  exact combine hfs hms hPol

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor
  Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.TheoremC Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing
  Sarkozy.FourierArithmetic Sarkozy.Variance Sarkozy.Labellings Sarkozy.TheoremCBlock
  Sarkozy.SignedComponents Sarkozy.RecordInduction.Production Sarkozy.MainTarget

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "blocks" => paperAtomMap blockMap
local notation "Fₗ" => blockLift paperM0 blocks paperTail

/-- Single-factor insertion as a linear functional on slot laws. -/
noncomputable def insertionEnergy {J : Type} [Fintype J] [DecidableEq J] {X : J → Type}
    [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
    (μ : ∀ j,SlotMeasure (X j)) (b : J) (F : (∀ j,X j) → ℝ) : SlotMeasure (X b) →ₗ[ℝ] ℝ where
  toFun K := energyAt μ b K F
  map_add' K K' := energyAt_add _ b K K' _
  map_smul' a K := energyAt_smul _ b a K _

private theorem insertionEnergy_nonneg {J : Type} [Fintype J] [DecidableEq J] {X : J → Type}
    [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)] (μ : ∀ j,SlotMeasure (X j)) (b : J)
    (F : (∀ j,X j) → ℝ) (c : ReflectionCut Slot) (hμ : ∀ x,c.Positive (μ x)) (K : SlotMeasure (X b))
    (hp : c.Positive K) : 0 ≤ insertionEnergy μ b F K :=
  energyAt_nonneg c μ b (fun x _ => hμ x) hp F

/-- The energy with every other atom at the reference, evaluated on the actual lifted set. -/
noncomputable abbrev oneBlockEnergy (L : ℕ) (B : Finset ℤ) (b : ScaleAtom L) :
    AtomMeasure paperM0 blocks paperTail L b →ₗ[ℝ] ℝ :=
  insertionEnergy ((productionData H).R.law paperTail L) b (Fₗ L B)

theorem oneBlockEnergy_nonneg (L : ℕ) (B : Finset ℤ) (b : ScaleAtom L) {c : ReflectionCut Slot}
    (hc : IsFamilyCut c) (K : AtomMeasure paperM0 blocks paperTail L b) (hp : c.Positive K) :
    0 ≤ oneBlockEnergy H L B b K := by
  let μ := (productionData H).R.law paperTail L
  have hμ (x : ScaleAtom L) : c.Positive (μ x) := (productionData H).law_positive hc L x
  exact insertionEnergy_nonneg (J := ScaleAtom L) (X := BlockFrame.BlockLabel paperM0 blocks paperTail L)
    μ b (Fₗ L B) c hμ K hp

/-- Joint one-block fold and matching recovery in the actual integer-set energy of the
selected comparison theorem, with the native coefficients on both orientations. -/
theorem physical_oneBlock_credit (L : ℕ) (B : Finset ℤ) {b : Blk} {i : Fin 33} (hs : blockSite b = .inl i)
    (hn : MiddleNonempty (primes b)) (C : FoldComponents (primes b) hn) :
    let Y := oneBlockEnergy H L B (.inl (.inr b))
    Y (ChosenMiddle.restoredOneBlock b i hn C) ≤ Y (ChosenMiddle.oneBlockIncrement b i hn C) :=
  ChosenMiddle.eval_restoredOneBlock A hs hn C _
    (oneBlockEnergy_nonneg H L B (.inl (.inr b)) (Or.inr (Or.inr rfl)))
    (oneBlockEnergy_nonneg H L B (.inl (.inr b)) (Or.inl ⟨0,rfl⟩))

end Sarkozy.RecordInduction.Selected.Repair
