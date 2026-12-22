module

public import Supplement.PhysicalSelectedJointRetained
public import Supplement.PhysicalSelectedSymmetricFold
public import Sarkozy.OpsVariance.FoldFront
public import Sarkozy.OpsVariance.Selection
public import Sarkozy.OpsVariance.MatchPrice

/-! The four selected arms on each genuine middle atom. Their changes have zero
reserved-cut marginals. The old fold and matching laws have the piecewise centred
norms needed for the variance gains. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Finset Sarkozy.PrimeGram Sarkozy.SignedGram Sarkozy.SignedComponents Sarkozy.SignedDecomp
  Sarkozy.SignedEstimates Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.MiddleComparison
  Sarkozy.BlockSpecPaper Sarkozy.CancellationSteps Sarkozy.FirstStagePaper Sarkozy.MainFinal2
  Sarkozy.MainAnchor Sarkozy.NormBoundsPaper4 Sarkozy.Envelopes Sarkozy.PaperNumbers
  Sarkozy.SignedDecompCrude Sarkozy.FoldSymSkew Sarkozy.OpsVariance Sarkozy.TheoremC

/-- The piece's old-fold centred norm, before the common upper bound of 1/2000. -/
noncomputable def foldVarianceCap (i : Fin 33) : ℝ := ((gamX i:ℝ)+(eoX i:ℝ)*(rX i:ℝ))*(rX i:ℝ)

theorem foldVarianceCap_le (i : Fin 33) : foldVarianceCap i ≤ 1/2000 := by
  have h := (Rat.cast_le (K := ℝ)).mpr (symmetricReserve i).2
  push_cast at h
  exact h

theorem nativeFoldCollision {b : Blk} {i : Fin 33} (hs : blockSite b = .inl i) (hne : MiddleNonempty (primes b)) :
    CollisionPr (primes b) hne (foldVarianceCap i) := by
  let pr := primes b
  have h3 (j) : pr j%4=3 := (blockPrimes_mod_ge b j).1
  have h19 (j) : 19 ≤ pr j := (by decide : 19 ≤ 2^24).trans (SignedEstimates.blockPrime_ge b j)
  have hXp (j) : XQ i ≤ pr j := (blockPrimes_mem_piece hs j).1
  obtain ⟨h24,hs1,hs2,_⟩ := table_check i
  have hlocal (j) :
      0 ≤ ccolP pr j ∧ (gammaP pr j+eoP pr (ccolP pr) j*rP pr j)*rP pr j ≤ foldVarianceCap i := by
    let p := pr j
    have hXp' : (XQ i:ℝ) ≤ p := by exact_mod_cast hXp j
    have hG0 := gammaP_nonneg h19 j
    have hA := gammaP_le_GammaAP h19 j
    have hG : GammaAP pr j ≤ (gamX i:ℝ) := GammaA_le h24 hXp' hs2 hs1
    have hLeA := atomsAt_le h24 hXp' hs2 hs1 (hG0.trans hA) hG
    have hLeG := atomsAt_le h24 hXp' hs2 hs1 hG0 (hA.trans hG)
    have h5 : (5:ℝ) ≤ p := by exact_mod_cast (show 5 ≤ 2^24 by decide).trans (h24.trans (hXp j))
    have hcol : ccolP pr j = ccolPoly (atomsAt p (GammaAP pr j)) := cColS_eq h5 _
    have hc0 : 0 ≤ ccolP pr j := by rw [hcol]; exact ccolPoly_nonneg hLeA
    have hc : ccolP pr j ≤ (ccolX i:ℝ) := by rw [hcol,ccolX,ccolPoly_cast]; exact ccolPoly_mono hLeA
    have he : eoP pr (ccolP pr) j ≤ (eoX i:ℝ) := by
      rw [show eoP pr (ccolP pr) j = eoPoly (atomsAt p (gammaP pr j)) (ccolP pr j) from eoC_eq ..,
        eoX,eoPoly_cast]
      exact eoPoly_mono hLeG hc0 hc
    have hXb : (XQ i:ℝ) ≤ blockLeast b := by
      obtain ⟨j',hj'⟩ := blockLeast_mem b
      rw [←hj']; exact_mod_cast hXp j'
    have hbp (j') : (blockLeast b:ℝ) ≤ pr j' := by exact_mod_cast blockLeast_le b j'
    obtain ⟨hrp,hrX⟩ := scale_bounds i (blockScale_pos b).le (blockScale_sq_mul b) hbp hXb
    have hr := (hrp j).trans hrX
    have hr0 : 0 ≤ rP pr j := inv_nonneg.mpr (Real.sqrt_nonneg _)
    have he0 : 0 ≤ (eoX i:ℝ) := by exact_mod_cast (pos_check i).2.1
    exact ⟨hc0,mul_le_mul (add_le_add (hA.trans hG) (mul_le_mul he hr hr0 he0)) hr hr0
      (add_nonneg (hG0.trans (hA.trans hG)) (mul_nonneg he0 (hr0.trans hr)))⟩
  exact ⟨h19,ccolP pr,fun j => (hlocal j).1,fun j => VerifiedFold.native_collision (h3 j) (h19 j) _,
    fun j => (hlocal j).2⟩

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.TheoremC Sarkozy.BlockFrame
  Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PartVRecords Sarkozy.MiddleRefinement Sarkozy.BlockSpecPaper
  Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor Sarkozy.RecordInduction.BlockClosing
  Sarkozy.Comparison Sarkozy.OpsVariance Sarkozy.Variance Sarkozy.FirstStagePaper
  Sarkozy.SignedComponents Sarkozy.ClassInputsPaper Sarkozy.MiddleComparison Sarkozy.ComparisonLawPaper Sarkozy.SignedGram
  Sarkozy.EnvelopeEnergiesPaper Sarkozy.RecordInduction.Production Sarkozy.MainTarget

/-- Native fold and matching tags with their own centred old law and zero-marginal change. -/
structure MiddleVarianceArms {X T : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    (Δ : T → SlotMeasure X) (D : T → ChangeType → SlotMeasure X) (kF kE : ℝ) where
  fold : Finset T
  matching : Finset T
  fold_size : fold.card = 2
  matching_size : matching.card = 2
  separate : Disjoint fold matching
  fold_zero : ∀ t ∈ fold,ZeroMarginals reservedCut (Δ t)
  matching_zero : ∀ t ∈ matching,ZeroMarginals reservedCut (Δ t)
  foldWeight : T → (Slot → X) → ℝ
  matchingWeight : T → (Slot → X) → ℝ
  fold_record : ∀ t ∈ fold,RecordLawIs (foldWeight t) (D t) kF
  matching_record : ∀ t ∈ matching,RecordLawIs (matchingWeight t) (D t) kE
  fold_moment : ∀ t ∈ fold,∀ e,RecordMoment (D t e) params.densityExponent
  matching_moment : ∀ t ∈ matching,∀ e,RecordMoment (D t e) params.densityExponent

namespace MiddleVarianceArms

variable {X T : Type} [Fintype X] [DecidableEq X] [Nonempty X] {Δ : T → SlotMeasure X}
  {D : T → ChangeType → SlotMeasure X} {kF kE : ℝ} (R : MiddleVarianceArms Δ D kF kE)

theorem fold_law (t) (ht : t ∈ R.fold) : RecordLawAt (D t) kF := ⟨_,R.fold_record t ht⟩
theorem matching_law (t) (ht : t ∈ R.matching) : RecordLawAt (D t) kE := ⟨_,R.matching_record t ht⟩

end MiddleVarianceArms

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A)
local notation "I" => U.toPrefix (hMR := hMR) (hFour := hFour) ChosenMiddle.prices

private theorem arm_diagonal_moment {b : Blk} (hn : MiddleNonempty (primes b))
    (ρ : FiniteLaw (ZMod 6 × Fin 2 → PartV.BlockLabel (primes b))) (t : PType) (k : t.Pat)
    (hL : t ≠ .L) (hC : t ≠ .C) :
    RecordMoment (env (middleBlockFieldLaws (primes b) hn ρ) (true,⟨t,k⟩)) params.densityExponent := by
  have h64 (j) : 64 ≤ primes b j := (show 64 ≤ Q3 by decide).trans (blockPrimes_mod_ge b j).2
  have hm := middle_diagonal_L66 (primes b) hn ρ h64 (true,⟨t,k⟩) hL hC
  rw [middle_diagonal_eq]
  simpa only [one_smul] using recordMoment_smul_law _ hm (θ := params.densityExponent)
    (by norm_num [params]) (by norm_num [params]) 1

theorem arms_moments {b : Blk} (S : PaperBlockSpec blockMap b) (SD : SpecData hW firstInputs S) :
    let a := atomOf hW firstInputs S SD
    (∀ t ∈ foldIdx hW firstInputs S SD,∀ e,RecordMoment (a.D t e) params.densityExponent) ∧
    (∀ t ∈ matchIdx hW firstInputs S SD,∀ e,RecordMoment (a.D t e) params.densityExponent) := by
  cases S with
  | upper _ => exact ⟨fun _ ht => (notMem_empty _ ht).elim,fun _ ht => (notMem_empty _ ht).elim⟩
  | middleUniform M | middleIndividual M | middleCoherent M =>
    intro a
    constructor
    · intro t ht e
      obtain ⟨j,_,rfl⟩ := mem_image.mp ht
      exact arm_diagonal_moment M.hne _ .D (foldPat j) (by decide) (by decide)
    · intro t ht e
      obtain ⟨j,_,rfl⟩ := mem_image.mp ht
      exact arm_diagonal_moment M.hne _ .S j (by decide) (by decide)

/-- Identify both native old laws with their real component weights, retaining
the two distinct orientation tags for aggregate matching credits. -/
def ArmRealization {T X : Type} [DecidableEq T] (keys : Finset T)
    (w : T → X → ℝ) (rows : Fin 2 → X → ℝ) : Prop :=
  ∃ e : Fin 2 → T, Function.Injective e ∧ univ.image e = keys ∧ ∀ j,w (e j)=rows j

noncomputable def oldFoldRow (w : Target.Weil) (b : Blk) (j : Fin 2) :=
  (blockFold (primes b) (blockNonempty w b) (PType.pat .D (foldPat j))).weight

noncomputable def oldMatchingRow (w : Target.Weil) (b : Blk) (j : Fin 2) :=
  (emit (blockGraphLaw (primes b) (Labellings.matchGraph (Fin 2)) (blockNonempty w b).E2)
    (midEmission (Labellings.matching j))).weight

theorem realize_middle_spec {b : Blk} (sp : PaperBlockSpec blockMap b)
    (sd : SpecData hW firstInputs sp) (hm : specUpper sp=false) :
    ArmRealization (foldIdx hW firstInputs sp sd) (foldLawIdx hW firstInputs sp sd) (oldFoldRow hW b) ∧
    ArmRealization (matchIdx hW firstInputs sp sd) (matchLawIdx hW firstInputs sp sd) (oldMatchingRow hW b) := by
  cases sp with
  | upper _ => exact False.elim (Bool.noConfusion hm)
  | middleUniform M | middleIndividual M | middleCoherent M =>
    exact ⟨⟨fun j => .inl (.inl j),fun _ _ h => Sum.inl.inj (Sum.inl.inj h),rfl,fun _ => rfl⟩,
      ⟨fun j => .inl (.inr (.inl j)),fun _ _ h => Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h)),rfl,fun _ => rfl⟩⟩

/-- The four typed tags are those of the actual prefix atom. In particular this construction
also covers repaired individual and coherent roots. -/
noncomputable def pricedMiddleVarianceArms (b : Blk) (i : Fin 33) (hs : blockSite b = .inl i) :
    let a := (I).toFamily.pre (.inr b)
    {R : MiddleVarianceArms a.Δ a.D (ChosenMiddle.foldVarianceCap i) (3/((blockLeast b:ℝ)-3)) //
      (ArmRealization R.fold R.foldWeight (oldFoldRow hW b) ∧
       ArmRealization R.matching R.matchingWeight (oldMatchingRow hW b)) ∧
      ∀ t∈R.matching,∀ u∈R.matching,∀ e,a.πt t e=a.πt u e} := by
  dsimp only
  rw [U.pre_middle ChosenMiddle.prices b i hs]
  let sp := spec A hW b
  let sd := middleData (hW := hW) (A := A) ChosenMiddle.prices b i hs
  let fc := selectedMiddleFolds hW sp (middleSite_notUpper b i hs)
  let f := foldIdx hW firstInputs sp sd
  let m := matchIdx hW firstInputs sp sd
  let k := ChosenMiddle.prices i
  have hz := zeroMarginals_atomM hW firstInputs MainFinal2.tPaper_nonneg MainFinal2.tPaper_le_one
    (firstInputs.bmin b) k.sF k.aF k.ℓ k.sE k.aE sp fc
  have hF0 : 0 ≤ ChosenMiddle.foldVarianceCap i := by
    have := ChosenMiddle.nativeFoldCollision hs (blockNonempty hW b)
    obtain ⟨hh,cc,hpos,hcol,hbound⟩ := this
    obtain ⟨j,_⟩ := blockLeast_mem b
    have hg := Sarkozy.PrimeGram.gammaP_nonneg hh j
    have he := Sarkozy.PrimeGram.eoP_nonneg hh hpos j
    have hr : 0 ≤ Sarkozy.PrimeGram.rP (primes b) j := inv_nonneg.mpr (Real.sqrt_nonneg _)
    exact (mul_nonneg (add_nonneg hg (mul_nonneg he hr)) hr).trans (hbound j)
  have hF1 := (ChosenMiddle.foldVarianceCap_le i).trans (by norm_num : (1:ℝ)/2000 ≤ 1)
  have hcol (sp' : PaperBlockSpec blockMap b) : CollisionAt (ChosenMiddle.foldVarianceCap i) sp' := by
    cases sp' with
    | upper _ => trivial
    | middleUniform M | middleIndividual M | middleCoherent M => exact ChosenMiddle.nativeFoldCollision hs M.hne
  have hcen := foldCenAt_of_collision sp (hcol sp)
  have hf := foldRecord_atomM hW firstInputs MainFinal2.tPaper_nonneg MainFinal2.tPaper_le_one
    (firstInputs.bmin b) k.sF k.aF k.ℓ k.sE k.aE sp fc hF0 hF1 hcen
  have h7 : 7 ≤ blockLeast b := (by decide : 7 ≤ 2^24).trans (two_pow_24_le_blockLeast b)
  have hm := matchRecord_atomM hW firstInputs MainFinal2.tPaper_nonneg MainFinal2.tPaper_le_one
    (firstInputs.bmin b) k.sF k.aF k.ℓ k.sE k.aE sp fc (blockLeast b) h7 (blockLeast_le b)
  have hshape : ∀ (sp' : PaperBlockSpec blockMap b) (sd' : SpecData hW firstInputs sp'), specUpper sp' = false →
      (foldIdx hW firstInputs sp' sd').card = 2 ∧ (matchIdx hW firstInputs sp' sd').card = 2 ∧
        Disjoint (foldIdx hW firstInputs sp' sd') (matchIdx hW firstInputs sp' sd') := by
    let fs := univ.image fun j : Fin 2 => (.inl (.inl j) : Chg ⊕ Del)
    let ms := univ.image fun j : Fin 2 => (.inl (.inr (.inl j)) : Chg ⊕ Del)
    have base : fs.card=2 ∧ ms.card=2 ∧ Disjoint fs ms := by
      refine ⟨?_,?_,disjoint_left.mpr ?_⟩
      · dsimp only [fs]
        rw [card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Sum.inl.inj h))]
        rfl
      · dsimp only [ms]
        rw [card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Sum.inr.inj (Sum.inl.inj h)))]
        rfl
      · intro t hft hmt
        obtain ⟨a,_,rfl⟩ := mem_image.mp hft
        obtain ⟨x,_,h⟩ := mem_image.mp hmt
        cases h
    intro sp' sd' hp
    cases sp' with
    | upper _ => exact False.elim (Bool.noConfusion (show true=false from hp))
    | middleUniform M | middleIndividual M | middleCoherent M => exact base
  obtain ⟨hfc,hmc,hdis⟩ := hshape sp sd (middleSite_notUpper b i hs)
  exact ⟨⟨f,m,hfc,hmc,hdis,fun t ht => hz t (foldIdx_subset_replIdx hW firstInputs sp sd ht),
    fun t ht => hz t (matchIdx_subset_replIdx hW firstInputs sp sd ht),
    foldLawIdx hW firstInputs sp sd,matchLawIdx hW firstInputs sp sd,hf,hm,(arms_moments sp sd).1,(arms_moments sp sd).2⟩,
    realize_middle_spec sp sd (middleSite_notUpper b i hs),fun t ht u hu e =>
      matchPrice_atomM hW firstInputs MainFinal2.tPaper_nonneg MainFinal2.tPaper_le_one
        (firstInputs.bmin b) k.sF k.aF k.ℓ k.sE k.aE sp fc t u ht hu e⟩

/-- The native fold and matching laws, indexed by the two physical orientations. -/
noncomputable def matchedMiddleVarianceArms (b : Blk) (i : Fin 33) (hs : blockSite b = .inl i) :
    let a := (I).toFamily.pre (.inr b)
    {R : MiddleVarianceArms a.Δ a.D (ChosenMiddle.foldVarianceCap i) (3/((blockLeast b:ℝ)-3)) //
      ArmRealization R.fold R.foldWeight (oldFoldRow hW b) ∧
      ArmRealization R.matching R.matchingWeight (oldMatchingRow hW b)} :=
  let v := pricedMiddleVarianceArms (hMR:=hMR) (hFour:=hFour) U b i hs
  ⟨v.val,v.property.1⟩

/-- The four physical zero-marginal variance arms at this selected middle
block, with old laws and local spectral caps. -/
noncomputable def middleVarianceArms (b : Blk) (i : Fin 33) (hs : blockSite b = .inl i) :
    let a := (I).toFamily.pre (.inr b)
    MiddleVarianceArms a.Δ a.D (ChosenMiddle.foldVarianceCap i) (3/((blockLeast b:ℝ)-3)) :=
  (matchedMiddleVarianceArms (hMR:=hMR) (hFour:=hFour) U b i hs).val

end Sarkozy.RecordInduction.Selected.Repair
