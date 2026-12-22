module

public import Supplement.PhysicalSelectedSignedDecomposition

/-! The direct Gram on every one-prime sector at the manuscript's recorded
signed-side shift. The higher sectors use the existing reserve gate. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
open Finset Matrix Sarkozy.PrimeGram Sarkozy.SignedGram Sarkozy.SignedComponents Sarkozy.SignedDecomp
  Sarkozy.SignedEstimates Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.MiddleComparison
  Sarkozy.BlockSpecPaper Sarkozy.CancellationSteps Sarkozy.FirstStagePaper Sarkozy.MainFinal2
  Sarkozy.MainAnchor Sarkozy.NormBoundsPaper4 Sarkozy.Envelopes Sarkozy.PaperNumbers

set_option maxHeartbeats 0 in
theorem signedGramReserve : ∀ k : Fin 33,
    (stU*gamX k+(eoX k+10)*rX k)*hX k ≤ value (rows k).side := by decide +kernel

private theorem singleton_selected (w : Target.Weil) {b : Blk} {k : Fin 33}
    (hs : blockSite b = .inl k) (hne : MiddleNonempty (primes b)) :
    singletonGram w hne (BlockSpecPaper.blockScale b) (side k) := by
  let pr := primes b
  let r := BlockSpecPaper.blockScale b
  have hr : 0 ≤ r := (blockScale_pos b).le
  have h3 (j) : pr j%4 = 3 := (blockPrimes_mod_ge b j).1
  have h19 (j) : 19 ≤ pr j := (by decide : 19 ≤ 16777216).trans (SignedEstimates.blockPrime_ge b j)
  have hXp (j) : XQ k ≤ pr j := (blockPrimes_mem_piece hs j).1
  have hXb : (XQ k:ℝ) ≤ blockLeast b := by
    obtain ⟨j,hj⟩ := blockLeast_mem b
    rw [← hj]
    exact_mod_cast hXp j
  have hbp (j) : (blockLeast b:ℝ) ≤ pr j := by exact_mod_cast blockLeast_le b j
  obtain ⟨hrp,hrX⟩ := scale_bounds k hr (blockScale_sq_mul b) hbp hXb
  obtain ⟨h24,hs1,hs2,hE⟩ := table_check k
  have h5 : 5 ≤ XQ k := (by decide : 5 ≤ 2^24).trans h24
  have hXp' (j) : (XQ k:ℝ) ≤ pr j := by exact_mod_cast hXp j
  have hbud : ∑ j, Real.log (pr j:ℝ) ≤ 570 := BlockAdapter.middleBudget_real ▸ (paperCell_budget b).1 k hs
  have hcard := card_le_of_budget (le_trans (by norm_num) h24) hXp hbud hE
  have hH : Hblock pr ≤ (hX k:ℝ) := by
    rw [hX_cast h5]
    exact Hblock_le (by exact_mod_cast h5) hXp' hcard
  intro j f g hf hg
  have hq : 0 ≤ rP pr j := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hG0 := gammaP_nonneg h19 j
  have hA := gammaP_le_GammaAP h19 j
  have hG : GammaAP pr j ≤ (gamX k:ℝ) := GammaA_le h24 (hXp' j) hs2 hs1
  have hLeA := atomsAt_le h24 (hXp' j) hs2 hs1 (hG0.trans hA) hG
  have hLeG := atomsAt_le h24 (hXp' j) hs2 hs1 hG0 (hA.trans hG)
  have hcol : ccolP pr j = ccolPoly (atomsAt (pr j) (GammaAP pr j)) :=
    cColS_eq (by exact_mod_cast h5.trans (hXp j)) _
  have hc0 : 0 ≤ ccolP pr j := by rw [hcol]; exact ccolPoly_nonneg hLeA
  have hc : ccolP pr j ≤ (ccolX k:ℝ) := by rw [hcol,ccolX,ccolPoly_cast]; exact ccolPoly_mono hLeA
  have heo := eoC_eq (pr j:ℝ) (gammaP pr j) (ccolP pr j)
  have he : eoP pr (ccolP pr) j ≤ (eoX k:ℝ) := by
    rw [show eoP pr (ccolP pr) j = eoPoly (atomsAt (pr j) (gammaP pr j)) (ccolP pr j) from heo,
      eoX,eoPoly_cast]
    exact eoPoly_mono hLeG hc0 hc
  have hprice : (stU:ℝ)*(gamX k:ℝ)+((eoX k:ℝ)+10)*(rX k:ℝ) ≥ 0 := by
    have hg' := hG0.trans (hA.trans hG)
    have he' : (0:ℝ) ≤ (eoX k:ℝ) := by exact_mod_cast (pos_check k).2.1
    have ht' : (0:ℝ) ≤ (stU:ℝ) := by norm_num [stU]
    exact add_nonneg (mul_nonneg ht' hg') (mul_nonneg (by linarith) (hr.trans hrX))
  have hgate : ((stU:ℝ)*(gamX k:ℝ)+((eoX k:ℝ)+10)*(rX k:ℝ))*(hX k:ℝ) ≤ side k := by
    have ht := Rat.cast_le (K := ℝ) |>.2 (signedGramReserve k)
    push_cast at ht
    exact ht
  have hscale : (sT tPaper*gammaP pr j + (eoP pr (ccolP pr) j + 10)*rP pr j)*rP pr j ≤
      r*side k/Hblock pr := by
    rw [le_div_iff₀ (Hblock_pos pr h19)]
    have hlead := mul_le_mul sT_le (hA.trans hG) hG0 (by norm_num [stU])
    have hnon : 0 ≤ (eoX k:ℝ)+10 := by
      have : (0:ℝ) ≤ (eoX k:ℝ) := by exact_mod_cast (pos_check k).2.1
      linarith
    have hright := mul_le_mul (show eoP pr (ccolP pr) j + 10 ≤ (eoX k:ℝ) + 10 by linarith) ((hrp j).trans hrX) hq hnon
    have hstep := mul_le_mul (add_le_add hlead hright) (hrp j) hq hprice
    calc _ ≤ _ := mul_le_mul_of_nonneg_right hstep (Hblock_pos pr h19).le
         _ = r*(((stU:ℝ)*(gamX k:ℝ)+((eoX k:ℝ)+10)*(rX k:ℝ))*Hblock pr) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hH hprice).trans hgate) hr
  have col : CollisionBound (hne.F2 j) (ccolP pr j) :=
    VerifiedFold.native_collision (h3 j) (h19 j) (hne.F2 j)
  have hs' : (sT tPaper*gammaP pr j + (eoP pr (ccolP pr) j + 10)*
      (√(Fintype.card (ZMod (pr j)):ℝ))⁻¹)*(√(Fintype.card (ZMod (pr j)):ℝ))⁻¹ ≤
        r*side k/Hblock pr := by rwa [ZMod.card]
  exact primeGramC_of_decomp (mP_nonneg hne j) (by norm_num : (0:ℝ) ≤ 10)
    (frame_block hne h3 h19 j) (oldDecomp_block hne h3 h19 j col) (signed_decomposition w hne j)
    hs' f g hf hg

theorem centeredPrimeGrams (w : Target.Weil) (A : LocalInputs) : CenteredPrimeGrams w A := by
  intro b k hs
  have aux (S : PaperBlockSpec blockMap b) (sh : ShapeAt k S) : singletonAt w (side k) S := by
    cases S with
    | upper _ => trivial
    | middleUniform M | middleIndividual M | middleCoherent M =>
      change singletonGram w M.hne M.r (side k)
      rw [sh.2.2]
      exact singleton_selected w hs M.hne
  exact aux _ (selected_shape A w b k hs)

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
