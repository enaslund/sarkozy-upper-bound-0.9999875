module

public import Supplement.PhysicalSelectedMiddleMatchingNativeStar
public import Supplement.PhysicalSelectedMiddleSkewArms

/-! The normalized N3 changed records on the actual CP4 constructor tags,
with their individual frame diagonals and the unrounded physical arm weight. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production Sarkozy.Structured Sarkozy.Comparison
  Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.OpsVariance Sarkozy.Variance
  Sarkozy.FirstStagePaper Sarkozy.TheoremCBlock Sarkozy.PartVRecords Sarkozy.Allocation Sarkozy.ClassData
  Sarkozy.MiddleRefinement Sarkozy.MiddleComparison Sarkozy.SignedComponents Sarkozy.Labellings Sarkozy.SignedDecomp
  Sarkozy.SignedEstimates Sarkozy.MiddleRecords Sarkozy.ComparisonLawPaper ChosenMiddle

set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192

/-- Both actual matching orientations have the individually identified old
half diagonal and the physical normalized leading/remainder estimate. -/
def Tagged (w : Target.Weil) (b : Blk) (α : ℝ) {T : Type} (δ D : T→SlotMeasure (BlockLabel (primes b))) : Prop :=
  ∃ tag : Fin 2 ↪ T,∀s,
    D (tag s)=reservedCut.diagonalLaw (MatchingPair.halfWeight w b s) ∧
    ∀ (F G : MatchingPair.Half b→ℝ),
      |reservedCut.form (changePart .skew (δ (tag s))) F G-α*(nativeLead b s F G/radius b)| ≤
        10*α*radius b^2*nativeNorm w b s F G

private theorem frame_tags {b : Blk} (w : Target.Weil) (i : Fin 33) (hne : MiddleNonempty (primes b))
    (root : FiniteLaw (ZMod 6×Fin 2→BlockLabel (primes b))) (W : MiddleWeights) (I : MiddleInputs)
    {r : ℝ} (hr : 0 ≤ r) (hW : W=pieceWeights i) (hI : I=pieceInputs i) (hr' : r=radius b) :
    let D := middleFrame (primes b) hne root W I hr (firstInputs.bmin b) (classThree_blockPrimes b)
    let κ := prices i
    let R := (ofFoldM (primes b) (classThree_blockPrimes b) hne root W I hr (firstInputs.bmin b) (physicalFolds w b)
      MainFinal2.tPaper MainFinal2.tPaper_nonneg MainFinal2.tPaper_le_one (firstInputs.bmin b)
      κ.sF κ.aF κ.ℓ κ.sE κ.aE).toReplacements
    Tagged w b (matchingResources b i hne).1 R.delta (envT D) := by
  subst W I r
  intro D κ R
  let k := D.P⁻¹*(D.W.w .S*radius b)
  let α := (matchingResources b i hne).1
  have hk : 0 ≤ k := mul_nonneg (inv_nonneg.mpr D.P_pos.le) (mul_nonneg (D.W.w_nonneg _) hr)
  have hα : α=k*radius b := by
    change D.P⁻¹*(D.W.w .D*radius b^2)=(D.P⁻¹*(D.W.w .S*radius b))*radius b
    rw [show D.W.w .S=D.W.w .D by rfl]
    ring
  let tag : Fin 2 ↪ Chg ⊕ Del := ⟨fun s=>.inl (.inr (.inl s)),fun _ _ e=>Sum.inl.inj (Sum.inr.inj (Sum.inl.inj e))⟩
  refine ⟨tag,fun s=>⟨?_,?_⟩⟩
  · rfl
  · intro F G
    let G₀ := foldChange (primes b) (classThree_blockPrimes b) hne root (pieceWeights i) (pieceInputs i) hr
      (firstInputs.bmin b) (physicalFolds w b) MainFinal2.tPaper (.inr (.inl s)) .skew
    have hex : reservedCut.form (changePart .skew (R.delta (tag s))) F G=k*reservedCut.form G₀ F G := by
      change reservedCut.form (changePart .skew ((D.P⁻¹*(D.W.w .S*radius b^1)) •
        (R.newMeas (.inr (.inl s))-recM D.F (true,chgPat (.inr (.inl s)))))) F G=_
      rw [pow_one,ComparisonLawPaper.changePart_smul,form_smul,ReplacementData.toReplacements_newMeas_match]
      rfl
    have h := (physical_native_star w b hne root (pieceWeights i) (pieceInputs i) hr (physicalFolds w b)
      MainFinal2.tPaper s F G).1
    change |reservedCut.form G₀ F G-nativeLead b s F G| ≤ 10*radius b^3*nativeNorm w b s F G at h
    have hdiv : α*(nativeLead b s F G/radius b)=k*nativeLead b s F G := by rw [hα];field_simp [(radius_pos b).ne']
    change |reservedCut.form (changePart .skew (R.delta (tag s))) F G-α*(nativeLead b s F G/radius b)| ≤ _
    rw [hex,hdiv,←mul_sub,abs_mul,abs_of_nonneg hk]
    exact (mul_le_mul_of_nonneg_left h hk).trans_eq (by change _=10*α*radius b^2*nativeNorm w b s F G;rw [hα];ring)

private theorem spec_tags {b : Blk} (w : Target.Weil) (i : Fin 33)
    (S : PaperBlockSpec blockMap b) (sh : ShapeAt i S) (hu : specUpper S=false) :
    let hn := blockNonempty w b
    let κ := prices i
    let sd := FoldSpec.toSpecDataM w firstInputs MainFinal2.tPaper_nonneg MainFinal2.tPaper_le_one
      (firstInputs.bmin b) κ.sF κ.aF κ.ℓ κ.sE κ.aE S (selectedMiddleFolds w S hu)
    let A := atomOf w firstInputs S sd
    Tagged w b (matchingResources b i hn).1 A.Δ (fun t=>A.D t .skew) := by
  cases S with
  | upper _ => contradiction
  | middleUniform M | middleIndividual M | middleCoherent M =>
    obtain ⟨hw,hI,hr⟩ := sh
    intro hn κ sd A
    exact frame_tags w i M.hne _ M.W M.I M.hr hw hI (hr.trans (MainFinal.blockScale_eq_inv_sqrt b))

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A)
local notation "I₀" => U.toPrefix (hMR:=hMR) (hFour:=hFour) prices

/-- The two matching arms of the selected CP4 comparison itself, uniformly
in the refinement and complement. The returned map is injective. -/
theorem actual_cp4_matching_stars {G : Refinement (I₀).toFamily} {d : LedgerInputs.Channel→ℝ}
    (H : ComplementBounds (I:=(I₀).toFamily) (prefixOnly (I:=I₀) G) d)
    (L : ℕ) (b : Blk) (i : Fin 33) (hs : blockSite b=.inl i) :
    let a : ScaleAtom L := .inl (.inr b)
    Tagged hW b (meanMatchingResources hW L a).1 ((productionData H).CL.Δ L a)
      (fun t=>(productionData H).CL.D L a t .skew) := by
  let site := (I₀).toFamily.pre (.inr b)
  have hn : Tagged hW b (matchingResources b i (blockNonempty hW b)).1 site.Δ (fun t=>site.D t .skew) := by
    dsimp only [site]
    rw [U.pre_middle prices b i hs]
    exact spec_tags hW i (spec A hW b) (selected_shape A hW b i hs) (middleSite_notUpper b i hs)
  dsimp only
  simp only [meanMatchingResources,hs]
  exact hn

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
