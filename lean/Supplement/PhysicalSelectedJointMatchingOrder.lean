module

public import Supplement.PhysicalSelectedJointChiAllocation
public import Sarkozy.FiveType.PolarizationTensor
public import Sarkozy.FiveType.PolarizationSupport

/-! Two-layer polarization on the actual matching pair and its two merged
records, before the one-block square-step energy is applied. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Finset Sarkozy.TheoremC Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.FiveType
  Sarkozy.MainAnchor Sarkozy.FirstStagePaper Sarkozy.MiddleRecords Sarkozy.MiddleComparison Sarkozy.SignedComponents
  Sarkozy.BlockSpecPaper Sarkozy.OpsVariance Sarkozy.MiddleRefinement Sarkozy.PartVRecords Sarkozy.ClassData
  Sarkozy.PaperNumbers Sarkozy.RecordInduction.Production Sarkozy.BlockAnchor

noncomputable abbrev oldMerge (b : Blk) (i : Fin 33) (hn : MiddleNonempty (primes b)) (j : Fin 2) :=
  signedIntegral (midComponent (jointFrame b i hn).F (true,⟨.R,(j,j.castSucc)⟩)).weight

noncomputable def matchingEpsilon (b : Blk) (i : Fin 33) := ((pieceInputs i).f₂+(pieceInputs i).h₂)*BlockSpecPaper.blockScale b

private theorem merge_eq {X : Type} [Fintype X] [DecidableEq X] (F : MiddleFieldLaws X)
    (h : DatumHyp (F.two .E) (F.two .F) (F.two .L)) (s : Fin 2) (k : Fin 3) :
    signedIntegral (midComponent F (true,⟨.R,(s,k)⟩)).weight = pushL ((fieldDatum h).compG s k) toSlot₂ := by
  change signedIntegral (emit (F.two .E) (midEmission fun u => (merge s k u).castSucc)).weight = _
  rw [emit_mid_eq]
  change _ = pushL (lawL (patternLaw (merge s k) (gamOf (objLaw (F.two .E))))) toSlot₂
  rw [lawL_merge]

private theorem fold_eq {X : Type} [Fintype X] [DecidableEq X] (F : MiddleFieldLaws X)
    (h : DatumHyp (F.two .E) (F.two .F) (F.two .L)) (j : Fin 3) :
    signedIntegral (midComponent F (true,⟨.D,j⟩)).weight = pushL ((fieldDatum h).compF j) toSlot₂ :=
  emit_mid_eq _ (Labellings.fold j)

private theorem match_eq {X : Type} [Fintype X] [DecidableEq X] (F : MiddleFieldLaws X)
    (h : DatumHyp (F.two .E) (F.two .F) (F.two .L)) (j : Fin 2) :
    signedIntegral (midComponent F (true,⟨.S,j⟩)).weight = pushL ((fieldDatum h).compE j) toSlot₂ :=
  emit_mid_eq _ (Labellings.matching j)

private theorem twoLayer_order {X : Type} [Fintype X] [DecidableEq X] (F : MiddleFieldLaws X)
    (h : DatumHyp (F.two .E) (F.two .F) (F.two .L)) {f0 e0 r : ℝ} (hr : RowBounds (fieldDatum h) f0 e0 r) :
    (firstChamberCut 0).Below
      ((signedIntegral (midComponent F (true,⟨.D,foldPat 0⟩)).weight)+(signedIntegral (midComponent F (true,⟨.D,foldPat 1⟩)).weight))
      (((signedIntegral (midComponent F (true,⟨.S,0⟩)).weight)+(signedIntegral (midComponent F (true,⟨.S,1⟩)).weight))+
        ((f0+e0)*r) • ((signedIntegral (midComponent F (true,⟨.R,(0,0)⟩)).weight)+(signedIntegral (midComponent F (true,⟨.R,(1,1)⟩)).weight))) := by
  let Φ := fieldDatum h
  have ho := (Φ.polarization_b (eF:=f0*r) (eE:=e0*r) (ε:=(f0+e0)*r)
    (fun z hz => (hr z hz).1) (fun z hz => (hr z hz).2) (by linarith)).1
  have hpush := pushL_firstCut_positive (fun (x : Fin 2 → X) p => x (layerFin p.2)) _ 0 ho
  rw [fold_eq F h,fold_eq F h,match_eq F h,match_eq F h,merge_eq F h,merge_eq F h]
  exact hpush

/-- The actual aligned matchings, with their two specific merges, dominate
the two actual old folds in the first chamber. -/
theorem physical_matching_order (A : LocalInputs) {b : Blk} {i : Fin 33} (hs : blockSite b=.inl i)
    (hn : MiddleNonempty (primes b)) :
    (firstChamberCut 0).Below (oldFold b i hn 0+oldFold b i hn 1)
      ((oldMatching b i hn 0+oldMatching b i hn 1) + matchingEpsilon b i • (oldMerge b i hn 0+oldMerge b i hn 1)) := by
  let pr := primes b
  let h := middleBlock_datumHyp₂ pr hn
  let t := root i
  have hr := (root_rows pr hn t _ _ _).mp (Sarkozy.RecordInduction.Selected.rows A b i hs hn t).1
  have ho := twoLayer_order (middleBlockFieldLaws pr hn (uniformRoot pr hn)) h hr
  exact ho

private theorem pushSlotBracket {X Y : Type} (κ : Y → Chamber × Layer → X)
    (a : Chamber) {A K B : ((ZMod 6 → Y) → ℝ) →ₗ[ℝ] ℝ} (h : (chamberCut a).Bracket A K B) :
    let T := fun (z : ZMod 6 → Y) (v : Slot) => κ (z v.1) v.2
    (firstChamberCut a).Bracket (pushL A T) (pushL K T) (pushL B T) := by
  refine ⟨pushL_firstCut_positive κ _ a h.left_positive,pushL_firstCut_positive κ _ a h.right_positive,?_⟩
  let lift (f : ((firstChamberCut a).Half → X) → ℝ) (z : (chamberCut a).Half → Y) :=
    f (fun v => κ (z ⟨v.1.1,mem_firstChamberCut_half v.2⟩) v.1.2)
  exact fun f g => h.nonneg (lift f) (lift g)

private theorem twoLayer_brackets {X : Type} [Fintype X] [DecidableEq X] (F : MiddleFieldLaws X)
    (h : DatumHyp (F.two .E) (F.two .F) (F.two .L)) {f0 e0 r : ℝ} (hr : RowBounds (fieldDatum h) f0 e0 r) :
    let Q (j : Fin 2) := signedIntegral (midComponent F (true,⟨.S,j⟩)).weight + ((f0+e0)*r) •
      signedIntegral (midComponent F (true,⟨.R,(j,j.castSucc)⟩)).weight
    let K (j : Fin 2) := signedIntegral (midComponent F (true,⟨.D,foldPat j⟩)).weight
    (firstChamberCut 0).Bracket (Q 0) (K 0) (Q 1) ∧
    (firstChamberCut 0).Bracket (Q 1) (K 1) (Q 0) := by
  intro Q K
  let Φ := fieldDatum h
  let ε := (f0+e0)*r
  have hf := Φ.bracket_F1 (fun z hz => (hr z hz).1) (fun z hz => (hr z hz).2)
    (show f0*r+e0*r≤ε by dsimp [ε];linarith)
  have ht : (chamberCut 0).Bracket (Φ.QE1 ε) (Φ.compF 2) (Φ.QE0 ε) := by
    refine ⟨hf.right_positive,hf.left_positive,fun f g => ?_⟩
    rw [Φ.K_transpose]
    linarith only [hf.nonneg g f]
  have q0 : Q 0=pushL (Φ.QE0 ε) toSlot₂ := by
    dsimp only [Q]
    rw [match_eq F h,merge_eq F h]
    ext f
    rfl
  have q1 : Q 1=pushL (Φ.QE1 ε) toSlot₂ := by
    dsimp only [Q]
    rw [match_eq F h,merge_eq F h]
    ext f
    rfl
  have f1 : K 0=pushL (Φ.compF 1) toSlot₂ := fold_eq F h 1
  have f2 : K 1=pushL (Φ.compF 2) toSlot₂ := fold_eq F h 2
  rw [q0,q1,f1,f2]
  exact ⟨pushSlotBracket (fun (x : Fin 2 → X) p => x (layerFin p.2)) 0 hf,
    pushSlotBracket (fun (x : Fin 2 → X) p => x (layerFin p.2)) 0 ht⟩

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
/-- The two actual fold orientations are the off-diagonal blocks of a
single positive chamber matrix, in transpose positions. -/
theorem physical_matching_brackets (A : LocalInputs) {b : Blk} {i : Fin 33} (hs : blockSite b=.inl i)
    (hn : MiddleNonempty (primes b)) :
    let Q (j : Fin 2) := oldMatching b i hn j + matchingEpsilon b i • oldMerge b i hn j
    (firstChamberCut 0).Bracket (Q 0) (oldFold b i hn 0) (Q 1) ∧
    (firstChamberCut 0).Bracket (Q 1) (oldFold b i hn 1) (Q 0) := by
  let pr := primes b
  let h := middleBlock_datumHyp₂ pr hn
  have hr := (root_rows pr hn (root i) _ _ _).mp (Sarkozy.RecordInduction.Selected.rows A b i hs hn (root i)).1
  let M := middleBlockFieldLaws pr hn (uniformRoot pr hn)
  have ho := twoLayer_brackets M h hr
  intro Q
  dsimp only [Q]
  simp only [oldFold,oldMerge,oldMatching,matchingEpsilon,jointFrame,middleFrame,midComponent,middleBlockFieldLaws,PType.field] at ⊢
  simpa only [M,pr,midComponent,middleBlockFieldLaws,PType.field] using ho

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
