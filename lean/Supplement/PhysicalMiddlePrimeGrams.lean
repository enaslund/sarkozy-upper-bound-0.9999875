module

public import Supplement.PhysicalMiddlePrices
public import Sarkozy.SignedGram.Paper

/-! Reduce the signed-side Grams at the chosen prices to the centred
first-fold Gram at each prime, and the centred norms used to pay for
sectors containing at least two primes. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Sarkozy.TheoremC Sarkozy.PartV Sarkozy.PartVRecords Sarkozy.PartVLaws
  Sarkozy.BlockSpecPaper Sarkozy.CancellationSteps Sarkozy.FirstStagePaper
  Sarkozy.MiddleComparison Sarkozy.SignedComponents Sarkozy.SignedGram
  Sarkozy.MainAnchor Sarkozy.ComparisonLawPaper

variable (hW : Target.Weil)

/-- The prime kernels of the paper's three repaired fold components on this
block. The root of its reference law can be uniform, individual or coherent. -/
noncomputable abbrev foldComponents {b : Blk} (hne : MiddleNonempty (blockPrimes blockMap b)) :=
  paperComponents (SignedEstimates.paperMiddleEstimates hW b hne).toDC

def primeAtSpec {b : Blk} (d : ℝ) : PaperBlockSpec blockMap b → Prop
  | .upper _ => True
  | .middleUniform M => PrimeAt (primes b) M.hne (foldComponents hW M.hne) M.r d
  | .middleIndividual M => PrimeAt (primes b) M.hne (foldComponents hW M.hne) M.r d
  | .middleCoherent M => PrimeAt (primes b) M.hne (foldComponents hW M.hne) M.r d

theorem reflected_components {b : Blk} (hne : MiddleNonempty (primes b)) :
    Reflected (foldComponents hW hne) :=
  blockComponents_reflected _ _ _ _ _ _ _

theorem sides_of_prime {b : Blk} (hne : MiddleNonempty (primes b))
    (root : FiniteLaw (ZMod 6 × Fin 2 → BlockLabel (primes b))) (W : MiddleWeights) (I : MiddleInputs)
    {r d : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d) (κ : MainFinal.MiddleConsts)
    (hp : PrimeAt (primes b) hne (foldComponents hW hne) r d) :
    MiddleRefinement.SignedSideGrams
      (middleFrame (primes b) hne root W I hr (firstInputs.bmin b) (classThree_blockPrimes b))
      ((ofFoldM (primes b) (classThree_blockPrimes b) hne root W I hr (firstInputs.bmin b)
        (foldComponents hW hne) MainFinal2.tPaper MainFinal2.tPaper_nonneg MainFinal2.tPaper_le_one
        (firstInputs.bmin b) κ.sF κ.aF κ.ℓ κ.sE κ.aE).toReplacements) d d := by
  have h19 (j) : 19 ≤ primes b j := (by decide : 19 ≤ 16777216).trans (SignedEstimates.blockPrime_ge b j)
  have hS := sectorInputs_of_prime hp
  have hO := opGramAt_of_sectorAt h19 hr hd hS
  obtain ⟨σ, H, hσ, hm, hH, ho⟩ := gramAt_of_opGramAt (fun j => (blockPrimes_mod_ge b j).1) h19 hr hd hO
  have g := signedSideGrams_of_opGram (classThree_blockPrimes b) root W I hr (firstInputs.bmin b)
    (foldComponents hW hne) (reflected_components hW hne) MainFinal2.tPaper_nonneg
    MainFinal2.tPaper_le_one hσ hσ hm hH hH ho
  exact ⟨g.gram₁, g.gram₂⟩

/-- The remaining signed-fold estimate on each block consists of single-prime
centred forms and their norm ceilings at the shift `r d / H_B`. -/
def PrimeFoldBounds (A : LocalInputs) : Prop :=
  ∀ b i, blockSite b = .inl i → primeAtSpec hW (side i) (spec A hW b)

private theorem sides_at_spec {b : Blk} {d : ℝ} (hd : 0 ≤ d) (κ : MainFinal.MiddleConsts)
    (S : PaperBlockSpec blockMap b) (hu : specUpper S = false) (hp : primeAtSpec hW d S) :
    MiddleRefinement.SpecSides hW firstInputs d d S
      (FoldSpec.toSpecDataM hW firstInputs MainFinal2.tPaper_nonneg MainFinal2.tPaper_le_one
        (firstInputs.bmin b) κ.sF κ.aF κ.ℓ κ.sE κ.aE S (selectedMiddleFolds hW S hu)) := by
  cases S with
  | upper _ => contradiction
  | middleUniform M | middleIndividual M | middleCoherent M =>
    exact sides_of_prime hW M.hne _ M.W M.I M.hr hd κ hp

theorem foldGrams_of_prime {A : LocalInputs} (P : PrimeFoldBounds hW A) : FoldGrams hW A := by
  intro b i hs
  have hd : 0 ≤ side i := by unfold side value; positivity
  exact sides_at_spec hW hd (prices i) (spec A hW b) (middleSite_notUpper b i hs) (P b i hs)

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
