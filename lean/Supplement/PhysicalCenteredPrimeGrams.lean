module

public import Supplement.PhysicalComparisonPrimeFolds
public import Sarkozy.CompSharp.Paper

/-! For sectors with at least two primes, the coarse centered bounds
`2 r` on the reference and `35 r` on the components already pay the
chosen signed side. Only the singleton centered Gram estimate remains. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
open Sarkozy.TheoremC Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.BlockSpecPaper Sarkozy.CancellationSteps
  Sarkozy.FirstStagePaper Sarkozy.SignedGram Sarkozy.SignedDecomp Sarkozy.PrimeGram
  Sarkozy.NormBoundsPaper4 Sarkozy.CompSharp Sarkozy.SignedComponents Sarkozy.Mixing
  Sarkozy.MiddleComparison Sarkozy.MiddleRecords Sarkozy.PaperNumbers Sarkozy.BlockAdapter
open scoped BigOperators

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem sectorReserveGates : ∀ i : Fin 33,
    gamX i + eo73 i * rX i ≤ 2 ∧ 2 * rX i ≤ 1 ∧ 35 * rX i ≤ 1 ∧
    (4 + 627/500 * 35^2) * (rX i * hX i) ≤ value (rows i).side := by
  decide +kernel

private theorem reference_centred_at_scale {b : Blk} (k : Fin 33) (hne : MiddleNonempty (primes b))
    (hXp : ∀ j, XQ k ≤ primes b j) (hrp : ∀ j, rP (primes b) j ≤ BlockSpecPaper.blockScale b)
    (hrX : BlockSpecPaper.blockScale b ≤ (rX k:ℝ)) (j) :
    CentredNorm (mP hne j) (oldP hne j) (2 * BlockSpecPaper.blockScale b) := by
  let pr := primes b
  have h3 (j) : pr j % 4 = 3 := (blockPrimes_mod_ge b j).1
  have h19 (j) : 19 ≤ pr j := (by decide : 19 ≤ 16777216).trans (SignedEstimates.blockPrime_ge b j)
  obtain ⟨hX24,hs1,hs2,-⟩ := table_check k
  have hXp' (j) : (XQ k:ℝ) ≤ pr j := by exact_mod_cast hXp j
  have hG0 := gammaP_nonneg h19 j
  have hG : gammaP pr j ≤ (gamX k:ℝ) :=
    (gammaP_le_GammaAP h19 j).trans (GammaA_le hX24 (hXp' j) hs2 hs1)
  have hLe := atomsAt_le hX24 (hXp' j) hs2 hs1 hG0 hG
  let ccol : Coord recordedBandRule b → ℝ := fun _ => 73
  have heo : eoP pr ccol j = eoPoly (atomsAt (pr j) (gammaP pr j)) 73 := eoC_eq _ _ _
  have he0 : 0 ≤ eoP pr ccol j := by rw [heo]; exact eoPoly_nonneg hLe (by norm_num)
  have he : eoP pr ccol j ≤ (eo73 k:ℝ) := by
    rw [heo,eo73,eoPoly_cast]
    exact eoPoly_mono hLe (by norm_num) (by norm_num)
  have col (a) : CollisionBound (hne.F2 a) (ccol a) := by
    obtain ⟨hR,h3',-⟩ := primeHyps h3 h19 a
    apply collisionBound_73 (hne.F2 a) hR h3'
    rw [ZMod.card]
    exact hX24.trans (hXp a)
  have hr0 : 0 ≤ rP pr j := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hrX0 := (blockScale_pos b).le.trans hrX
  refine centredNorm_mono (mP_nonneg hne j) (ref_centred pr hne h3 h19 col j)
    (add_nonneg (mul_nonneg hG0 hr0) (mul_nonneg he0 (mul_nonneg hr0 hr0))) ?_
  have h1 := mul_le_mul hG (hrp j) hr0 (hG0.trans hG)
  have h2 := mul_le_mul he (mul_le_mul ((hrp j).trans hrX) (hrp j) hr0 hrX0)
    (mul_nonneg hr0 hr0) (he0.trans he)
  have hprice : (gamX k:ℝ) + (eo73 k:ℝ)*(rX k:ℝ) ≤ 2 := by
    exact_mod_cast (sectorReserveGates k).1
  calc _ ≤ (gamX k:ℝ) * BlockSpecPaper.blockScale b + (eo73 k:ℝ) * ((rX k:ℝ) * BlockSpecPaper.blockScale b) := add_le_add h1 h2
    _ = ((gamX k:ℝ) + (eo73 k:ℝ) * (rX k:ℝ)) * BlockSpecPaper.blockScale b := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hprice (blockScale_pos b).le

variable (hW : Target.Weil)

def singletonGram {b : Blk} (hne : MiddleNonempty (primes b)) (r d : ℝ) : Prop :=
  let σ := r*d/Hblock (primes b)
  ∀ j, PrimeGramC (mP hne) (oldP hne) (compP hne (foldComponents hW hne))
    (signedCoef MainFinal2.tPaper) σ σ j

private theorem primeAt_of_singleton {b : Blk} {k : Fin 33} (hs : blockSite b = .inl k)
    (hne : MiddleNonempty (primes b)) {r : ℝ} (hrb : r = BlockSpecPaper.blockScale b)
    (G : singletonGram hW hne r (side k)) :
    PrimeAt (primes b) hne (foldComponents hW hne) r (side k) := by
  subst r
  let pr := primes b
  let r := BlockSpecPaper.blockScale b
  have hr : 0 ≤ r := (blockScale_pos b).le
  have h19 (j) : 19 ≤ pr j := (by decide : 19 ≤ 16777216).trans (SignedEstimates.blockPrime_ge b j)
  have hXp (j) : XQ k ≤ pr j := (blockPrimes_mem_piece hs j).1
  have hXb : (XQ k:ℝ) ≤ blockLeast b := by
    obtain ⟨j,hj⟩ := blockLeast_mem b
    rw [← hj]
    exact_mod_cast hXp j
  have hbp (j) : (blockLeast b:ℝ) ≤ pr j := by exact_mod_cast blockLeast_le b j
  obtain ⟨hrp,hrX⟩ := scale_bounds k hr (blockScale_sq_mul b) hbp hXb
  obtain ⟨hX24,-,-,hE⟩ := table_check k
  have hbud : ∑ j, Real.log (pr j:ℝ) ≤ 570 := middleBudget_real ▸ (paperCell_budget b).1 k hs
  have hcard := card_le_of_budget (le_trans (by norm_num) hX24) hXp hbud hE
  have h5 : 5 ≤ XQ k := (by decide : 5 ≤ 2^24).trans hX24
  have hH : Hblock pr ≤ (hX k:ℝ) := by
    rw [hX_cast h5]
    exact Hblock_le (by exact_mod_cast h5) (fun j => by exact_mod_cast hXp j) hcard
  obtain ⟨-,g0,g1,g2⟩ := sectorReserveGates k
  refine ⟨G, 2*r, 35*r, by positivity, ?_, by positivity, ?_, ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left hrX (by norm_num : (0:ℝ) ≤ 2)).trans (by exact_mod_cast g0)
  · exact (mul_le_mul_of_nonneg_left hrX (by norm_num : (0:ℝ) ≤ 35)).trans (by exact_mod_cast g1)
  · exact reference_centred_at_scale k hne hXp hrp hrX
  · intro c j
    let D := (SignedEstimates.paperMiddleEstimates hW b hne).toDC
    have hc := comp35_blockComponents (fun j => (blockPrimes_mod_ge b j).1) h19 hne MainFinal2.tPaper_nonneg
      MainFinal2.tPaper_le_one D.M D.nonneg D.bound (fun a => hX24.trans (hXp a)) c j
    exact centredNorm_mono (mP_nonneg hne j) hc (mul_nonneg (by norm_num) (inv_nonneg.mpr (Real.sqrt_nonneg _)))
      (mul_le_mul_of_nonneg_left (hrp j) (by norm_num))
  · rw [le_div_iff₀ (Hblock_pos pr h19)]
    have hg : (4 + (627:ℝ)/500*35^2) * ((rX k:ℝ)*(hX k:ℝ)) ≤ side k := by
      unfold side
      have h := Rat.cast_le (K := ℝ) |>.2 g2
      push_cast at h
      exact h
    have hrr := mul_le_mul hrX hH (Hblock_pos pr h19).le (hr.trans hrX)
    calc ((2*r)^2 + (1+MainFinal2.tPaper)*(35*r)^2) * Hblock pr
        = r*((4+(627:ℝ)/500*35^2)*(r*Hblock pr)) := by unfold MainFinal2.tPaper; ring
      _ ≤ r*((4+(627:ℝ)/500*35^2)*((rX k:ℝ)*(hX k:ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrr (by norm_num)) hr
      _ ≤ _ := mul_le_mul_of_nonneg_left hg hr

def singletonAt {b : Blk} (d : ℝ) : PaperBlockSpec blockMap b → Prop
  | .upper _ => True
  | .middleUniform M => singletonGram hW M.hne M.r d
  | .middleIndividual M => singletonGram hW M.hne M.r d
  | .middleCoherent M => singletonGram hW M.hne M.r d

/-- Positivity of the centered signed Gram on one-prime sectors at the
chosen shift. The sectors involving two or more primes are proved. -/
def CenteredPrimeGrams (A : LocalInputs) : Prop :=
  ∀ b i, blockSite b = .inl i → singletonAt hW (side i) (spec A hW b)

theorem primeFolds_of_centered {A : LocalInputs} (G : CenteredPrimeGrams hW A) : PrimeFoldBounds hW A := by
  intro b i hs
  have hspec (S : PaperBlockSpec blockMap b) (sh : ShapeAt i S) (hg : singletonAt hW (side i) S) :
      primeAtSpec hW (side i) S := by
    cases S with
    | upper _ => trivial
    | middleUniform M | middleIndividual M | middleCoherent M =>
      exact primeAt_of_singleton hW hs M.hne sh.2.2 hg
  exact hspec _ (selected_shape A hW b i hs) (G b i hs)

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
