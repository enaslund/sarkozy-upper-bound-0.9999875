module

public import Supplement.PhysicalSelectedJointProductMeans
public import Supplement.PhysicalSelectedJointSpectralFold
public import Supplement.PhysicalSelectedJointRootProducts

/-! The joint chamber rows and their numerical chi-square coefficients for
the actual middle blocks, for either of the two aligned fold orientations. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Filter Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.PaperFrame Sarkozy.DensityFibre
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production
  Sarkozy.FourierArithmetic Sarkozy.Structured Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.OpsVariance
  Sarkozy.Variance Sarkozy.Functional Sarkozy.DensityChain2 Sarkozy.DensityChain Sarkozy.IndexSupport
  Sarkozy.FirstStagePaper Sarkozy.MiddleRecords Sarkozy.Labellings Sarkozy.SignedComponents
  Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityUpgrade Sarkozy.MiddleComparison
  Sarkozy.TheoremCBlock Sarkozy.PartVRecords Sarkozy.DensityMoments Sarkozy.SignedDecomp

set_option synthInstance.maxSize 1024
attribute [local instance] orbitAtomGroup

local notation "blocks" => paperAtomMap blockMap
local notation "Fₗ" => blockLift paperM0 blocks paperTail

/-- The root or old-fold half law, with its selected physical orientation. -/
noncomputable def middleProductHalf (w : Target.Weil) (L : ℕ) (j : Fin 2) (takeRoot : Bool) :
    (a : ScaleAtom L) → FiniteLaw ((firstChamberCut (foldCutA j)).Half → BlockFrame.BlockLabel paperM0 blocks paperTail L a)
  | .inl (.inr b) => match blockSite b with
    | .inl i => if takeRoot then rootHalfLaw (primes b) (blockNonempty w b) (root i) j
                           else foldHalfLaw (primes b) (blockNonempty w b) j
    | .inr _ => FiniteLaw.point 0
  | .inl (.inl _) | .inr _ => FiniteLaw.point 0

noncomputable def middleProductFold (w : Target.Weil) (L : ℕ) (j : Fin 2) :
    (a : ScaleAtom L) → TheoremCBlock.AtomMeasure paperM0 blocks paperTail L a
  | .inl (.inr b) => match blockSite b with
    | .inl i => oldFold b i (blockNonempty w b) j
    | .inr _ => 0
  | .inl (.inl _) | .inr _ => 0

/-- Explicit chi-square upper bound on every selected middle piece. -/
noncomputable def productPieceChi (L : ℕ) : ScaleAtom L → ℝ
  | .inl (.inr b) => match blockSite b with
    | .inl i => if i.val<26 then uniformPieceChi i else (tiltedChiUnits i:ℝ)/10^13
    | .inr _ => 0
  | .inl (.inl _) | .inr _ => 0

/-- On a uniform row this is the certified range coefficient. On a tilted
row it is the exact finite-law coefficient from the physical root. -/
noncomputable def productPieceMaximum (w : Target.Weil) (L : ℕ) (j : Fin 2) : ScaleAtom L → ℝ
  | .inl (.inr b) => match blockSite b with
    | .inl i => pieceFoldCap b i (blockNonempty w b) j
    | .inr _ => 1
  | .inl (.inl _) | .inr _ => 1

/-- All selected middle factors meet the stronger diagonal L³⁰ moment at
their actual prime sets, in each fold orientation. -/
theorem middle_product_mixed (w : Target.Weil) (L : ℕ) (E : Finset (ScaleAtom L)) (hm : MiddleSupport E) (j : Fin 2)
    (a : {a // a∈E}) : MixedLpBound (diagLaw (firstChamberCut (foldCutA j)) (middleProductHalf w L j false a.val)) 30 1 := by
  obtain ⟨b,i,he,hs⟩ := hm _ a.property
  rw [he]
  simp only [middleProductHalf,hs,Bool.false_eq_true,ite_false]
  exact StrongFold.physical_diagonal_strong _ _ (fun k => (by decide : 2^18≤2^24).trans ((table_check i).1.trans (blockPrimes_mem_piece hs k).1))
    (fun k => (blockPrimes_mod_ge b k).1) j

private theorem half_translate (w : Target.Weil) (L : ℕ) (E : Finset (ScaleAtom L)) (hm : MiddleSupport E)
    (j : Fin 2) (rootRow : Bool) (a : {a // a∈E}) (s : BlockFrame.BlockLabel paperM0 blocks paperTail L a.val)
    (f : ((firstChamberCut (foldCutA j)).Half → BlockFrame.BlockLabel paperM0 blocks paperTail L a.val) → ℝ) :
    (middleProductHalf w L j rootRow a.val).expect (fun z => f (fun v => z v+s))=(middleProductHalf w L j rootRow a.val).expect f := by
  rcases a with ⟨a,ha⟩
  obtain ⟨b,i,rfl,hs⟩ := hm a ha
  cases rootRow
  · simpa only [middleProductHalf,hs,Bool.false_eq_true,ite_false] using foldHalf_translate _ (blockNonempty w b) j s f
  · simpa only [middleProductHalf,hs,ite_true] using rootHalf_translate _ (blockNonempty w b) (root i) j s f

private theorem row_prices (w : Target.Weil) (ao : Target.AhlgrenOno) (roots : TiltedPrimeRows)
    (L : ℕ) (E : Finset (ScaleAtom L)) (hm : MiddleSupport E) (j : Fin 2) (a : {a // a∈E}) :
    let ν := middleProductHalf w L j true a.val
    let μ := middleProductHalf w L j false a.val
    let M := productPieceMaximum w L j a.val
    (∀ y, μ.weight y=0 → ν.weight y=0) ∧ chiSq ν.weight μ.weight ≤ productPieceChi L a.val ∧
      1 ≤ M ∧ ∀ y,ν.weight y ≤ M*μ.weight y := by
  rcases a with ⟨a,ha⟩
  obtain ⟨b,i,rfl,hs⟩ := hm a ha
  let hn := blockNonempty w b
  simp only [middleProductHalf,productPieceChi,productPieceMaximum,hs,ite_true,Bool.false_eq_true,ite_false]
  have hM : rootFoldMaximum (primes b) hn (root i) j ≤ pieceFoldCap b i hn j := by
    by_cases h : i.val<26
    · simpa only [pieceFoldCap,h,ite_true] using (physical_uniform_piece hs h hn w ao j).1
    · simp only [pieceFoldCap,h,ite_false,le_rfl]
  refine ⟨physical_root_half_ac _ hn _ j,?_,(one_le_rootFoldMaximum _ hn _ j).trans hM,
    fun y => (rootFoldMaximum_dominates _ hn _ j y).trans (mul_le_mul_of_nonneg_right hM ((foldHalfLaw _ hn j).nonneg _))⟩
  by_cases h : i.val<26
  · rw [ite_eq_left h];exact (physical_uniform_piece hs h hn w ao j).2
  · rw [ite_eq_right h]
    simpa only [pieceFoldChi,h,ite_false] using pieceFoldChi_le_tilted_table hs (by omega) hn roots j

/-- The explicit tensorized chi-square at all 36 slots, and the product
range bound on the full law with uniform or exact tilted coefficients. -/
theorem actual_product_row_prices (w : Target.Weil) (ao : Target.AhlgrenOno) (roots : TiltedPrimeRows)
    (L : ℕ) (E : Finset (ScaleAtom L)) (hm : MiddleSupport E) (j : Fin 2) :
    let ν := FiniteLaw.tensor (fun a : {a // a∈E} => middleProductHalf w L j true a.val)
    let μ := FiniteLaw.tensor (fun a : {a // a∈E} => middleProductHalf w L j false a.val)
    let M := ∏ a : {a // a∈E},productPieceMaximum w L j a.val
    (∀ y,μ.weight y=0 → ν.weight y=0) ∧ chiSq ν.weight μ.weight ≤ (∏ a : {a // a∈E},(1+productPieceChi L a.val))-1 ∧
      1 ≤ M ∧ ∀ y,ν.weight y ≤ M*μ.weight y := by
  classical
  intro ν μ M
  have h := row_prices w ao roots L E hm j
  have hp (y) : ν.weight y ≤ M*μ.weight y := by
    dsimp only [ν,μ,M]
    rw [PartV.tensor_weight,PartV.tensor_weight,←prod_mul_distrib]
    exact prod_le_prod₀ (fun a _ => (middleProductHalf w L j true a.val).nonneg _) (fun a _ => (h a).2.2.2 _)
  refine ⟨fun y hy => le_antisymm (by simpa only [hy,mul_zero] using hp y) (ν.nonneg _),?_,?_,hp⟩
  · apply tensor_chiSq_le _ _ (fun _ _ => 0) (fun a => (h a).1) _ (fun a => (h a).2.1)
  · calc (1:ℝ) = ∏ _a : {a // a∈E},(1:ℝ) := by simp
         _ ≤ _ := prod_le_prod₀ (fun _ _ => zero_le_one) (fun a _ => (h a).2.2.1)

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) {G : Refinement (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily}
  {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (I := (U.toPrefix (hMR := hMR) (hFour := hFour) prices).toFamily)
    (prefixOnly (I := U.toPrefix (hMR := hMR) (hFour := hFour) prices) G) d)

noncomputable def alignedFoldEnergy (L : ℕ) (B : Finset ℤ) (E : Finset (ScaleAtom L)) (j : Fin 2) :=
  diagonalIntegral (tensorLaw (onBlocks E (middleProductFold hW L j) ((productionData H).R.law paperTail L))) (Fₗ L B)

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
/-- The two means in the chi-square estimate are the actual product-root
upper energy and the actual product of the selected old fold orientation. -/
theorem physical_aligned_fold_means (L : ℕ) (B : Finset ℤ) (E : Finset (ScaleAtom L))
    (hm : MiddleSupport E) (j : Fin 2) :
    let c := firstChamberCut (foldCutA j)
    let ν := FiniteLaw.tensor (fun a : {a // a∈E} => middleProductHalf hW L j true a.val)
    let μ := FiniteLaw.tensor (fun a : {a // a∈E} => middleProductHalf hW L j false a.val)
    let η := foldOrbitProduct H L B E c
    diagonalIntegral (tensorLaw (onBlocks E (middleFactor hW L true) ((productionData H).R.law paperTail L))) (Fₗ L B) ≤ ν.expect η ∧
    alignedFoldEnergy U H L B E j=μ.expect η := by
  intro c ν μ η
  let O := (productionData H).R.law paperTail L
  let R := middleFactor hW L true
  let F := middleProductFold hW L j
  let m (b : ScaleAtom L) := (middleProductHalf hW L j true b).weight
  let w (b : ScaleAtom L) := lawDensity (R b)
  have rh (a) (ha : a∈E) : (∀ y,0≤w a y) ∧ plusMarginal c (w a)=m a ∧ minusMarginal c (w a)=m a := by
    obtain ⟨b,i,rfl,hs⟩ := hm a ha
    let hn := blockNonempty hW b
    let r := midComponent (middleBlockFieldLaws (primes b) hn ((root i).law _ hn)) OpsVariance.rootIdx
    have he : w (.inl (.inr b))=r.weight := by
      change lawDensity (middleFactor hW L true (.inl (.inr b)))=r.weight
      simp only [middleFactor,hs,ite_true]
      change lawDensity (signedIntegral r.weight)=r.weight
      exact funext (Structured.lawDensity_signedIntegral_eq r.weight)
    have hi : plusMarginal c r.weight = (rootHalfLaw (primes b) hn (root i) j).weight :=
      (UpperComparison.halfMarginalPlus_signedIntegral c r.weight).symm.trans (oldRoot_half i hn j)
    have hmi : m (.inl (.inr b))=(rootHalfLaw (primes b) hn (root i) j).weight := by
      simp only [m,middleProductHalf,hs,ite_true]
    rw [he,hmi]
    exact ⟨r.nonneg,hi,(physical_root_halves (primes b) hn (root i) j).trans hi⟩
  have hw : (fun a => signedIntegral (w a))=R := by
    funext a
    apply LinearMap.ext; intro f
    exact (linearFunctional_density (R a) f).symm
  let K := onBlocks E (fun a => c.diagonalLaw (m a)) O
  have hd := energy_le_diag_blocks c O E (fun b _ => (productionData H).law_positive (isFamilyCut_fold j) L b)
    (Fₗ L B) w m (fun a ha => (rh a ha).1) (fun a ha => (rh a ha).2.1) (fun a ha => (rh a ha).2.2)
  rw [hw] at hd
  have mean (r : Bool) := physical_orbit_product_mean H L B E c (fun a => middleProductHalf hW L j r a.val)
    (half_translate hW L E hm j r)
  have sk : (fun a : {a // a∈E} => K a.val)=(fun a : {a // a∈E} => c.diagonalLaw ((middleProductHalf hW L j true a.val).weight)) :=
    funext fun a => ite_eq_left a.property
  have root := outsideEnergy_tensor H L B E K fun a ha => ite_eq_right ha
  rw [sk] at root
  refine ⟨hd.trans_eq (root.symm.trans (mean true)),?_⟩
  let FK := onBlocks E F O
  have ff (a : {a // a∈E}) : FK a.val=c.diagonalLaw ((middleProductHalf hW L j false a.val).weight) := by
    rw [show FK a.val=F a.val from ite_eq_left a.property]
    obtain ⟨b,i,he,hs⟩ := hm a.val a.property
    rw [he]
    simp only [F,middleProductFold,middleProductHalf,hs,Bool.false_eq_true,ite_false]
    exact (eq_diagonalLaw_of_isDiagonalAt c (isDiagonalAt_fold _ j)).trans (congrArg _ (oldFold_half i (blockNonempty hW b) j))
  have old := outsideEnergy_tensor H L B E FK fun a ha => ite_eq_right ha
  rw [funext ff] at old
  exact old.symm.trans (mean false)

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
