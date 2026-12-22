module

public import Supplement.SelectedSignedSymmetricPrice
public import Supplement.SelectedSignedSymmetricForm
public import Supplement.PhysicalSelectedComparisonFolds

/-! The one-prime symmetric comparison of the actual repaired folds, at the
published prices. Only the skew one-prime estimate remains in the fold input. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
open Finset Matrix Sarkozy.PrimeGram Sarkozy.SignedGram Sarkozy.SignedComponents Sarkozy.SignedDecomp
  Sarkozy.SignedEstimates Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.MiddleComparison
  Sarkozy.BlockSpecPaper Sarkozy.CancellationSteps Sarkozy.FirstStagePaper Sarkozy.MainFinal2
  Sarkozy.MainAnchor Sarkozy.NormBoundsPaper4 Sarkozy.Envelopes Sarkozy.PaperNumbers
  Sarkozy.SignedDecompCrude Sarkozy.FoldSymSkew

theorem selected_symmetric (w : Target.Weil) {b : Blk} {k : Fin 33} (hs : blockSite b = .inl k)
    (hne : MiddleNonempty (primes b)) (j) :
    SymPrime (primes b) hne (foldComponents w hne) tPaper ((prices k).sF*rP (primes b) j^2) j := by
  let pr := primes b
  let p := pr j
  let r := BlockSpecPaper.blockScale b
  have hp : 2^24 ≤ p := SignedEstimates.blockPrime_ge b j
  have h3 (l) : pr l%4=3 := (blockPrimes_mod_ge b l).1
  have h19 (l) : 19 ≤ pr l := (by decide : 19 ≤ 2^24).trans (SignedEstimates.blockPrime_ge b l)
  obtain ⟨hR,h3',h19'⟩ := primeHyps h3 h19 j
  have hXp (l) : XQ k ≤ pr l := (blockPrimes_mem_piece hs l).1
  have hXb : (XQ k:ℝ) ≤ blockLeast b := by
    obtain ⟨l,hl⟩ := blockLeast_mem b
    rw [←hl]
    exact_mod_cast hXp l
  have hbp (l) : (blockLeast b:ℝ) ≤ pr l := by exact_mod_cast blockLeast_le b l
  obtain ⟨hrp,hrX⟩ := scale_bounds k (blockScale_pos b).le (blockScale_sq_mul b) hbp hXb
  obtain ⟨h24,hs1,hs2,_⟩ := table_check k
  have h5 : 5 ≤ XQ k := (by decide : 5 ≤ 2^24).trans h24
  have hXp' : (XQ k:ℝ) ≤ p := by exact_mod_cast hXp j
  have hG0 := gammaP_nonneg h19 j
  have hA := gammaP_le_GammaAP h19 j
  have hG : GammaAP pr j ≤ (gamX k:ℝ) := GammaA_le h24 hXp' hs2 hs1
  have hLeA := atomsAt_le h24 hXp' hs2 hs1 (hG0.trans hA) hG
  have hLeG := atomsAt_le h24 hXp' hs2 hs1 hG0 (hA.trans hG)
  have hcol : ccolP pr j = ccolPoly (atomsAt p (GammaAP pr j)) :=
    cColS_eq (by exact_mod_cast h5.trans (hXp j)) _
  have hc0 : 0 ≤ ccolP pr j := by rw [hcol]; exact ccolPoly_nonneg hLeA
  have hc : ccolP pr j ≤ (ccolX k:ℝ) := by rw [hcol,ccolX,ccolPoly_cast]; exact ccolPoly_mono hLeA
  have he : eoP pr (ccolP pr) j ≤ (eoX k:ℝ) := by
    rw [show eoP pr (ccolP pr) j = eoPoly (atomsAt p (gammaP pr j)) (ccolP pr j) from eoC_eq ..,
      eoX,eoPoly_cast]
    exact eoPoly_mono hLeG hc0 hc
  have hrf : 0 ≤ rP pr j := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hr' := (hrp j).trans hrX
  obtain ⟨hgate,hsmall⟩ := symmetricReserve k
  have hgR := (Rat.cast_le (K := ℝ)).mpr hgate
  have hsR := (Rat.cast_le (K := ℝ)).mpr hsmall
  push_cast at hgR hsR
  have hqeq : (p:ℝ)⁻¹ = rP pr j^2 := by
    rw [rP,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have hcprice : ccolP pr j+548/100 ≤ (prices k).sF := by
    change _ ≤ (value (rows k).foldSym:ℝ)
    linarith
  have he' : 0 ≤ (eoX k:ℝ) := by exact_mod_cast (pos_check k).2.1
  have oldprice : gammaP pr j*rP pr j + eoP pr (ccolP pr) j*(p:ℝ)⁻¹ ≤ 1/2000 := by
    rw [hqeq,show gammaP pr j*rP pr j + eoP pr (ccolP pr) j*rP pr j^2 =
      (gammaP pr j+eoP pr (ccolP pr) j*rP pr j)*rP pr j by ring]
    exact (mul_le_mul (add_le_add (hA.trans hG) (mul_le_mul he hr' hrf he')) hr' hrf
      (add_nonneg (hG0.trans (hA.trans hG)) (mul_nonneg he' (hrf.trans hr')))).trans hsR
  have col : CollisionBound (hne.F2 j) (ccolP pr j) := VerifiedFold.native_collision (h3 j) (h19 j) _
  have hrec := recordForm_mono (record_form w hne j) (VerifiedFold.normalization_price hp)
  have h24' : 2^24 ≤ Fintype.card (ZMod p) := by rw [ZMod.card]; exact hp
  intro f g hf hg
  let N := √(mip (mP hne j) f f)*√(mip (mP hne j) g g)
  have hN : 0 ≤ N := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hd := oldDecomp_block hne h3 h19 j col f g hf hg
  have ho := oForm_bound (mP_nonneg hne j) hG0 (frame_block hne h3 h19 j f) (frame_block hne h3 h19 j g)
  rw [ZMod.card] at hd ho
  have href : |f ⬝ᵥ (oldP hne j *ᵥ g)| ≤ 1/2000*N := by
    change _ ≤ eoP pr (ccolP pr) j*(p:ℝ)⁻¹*N at hd
    change _ ≤ gammaP pr j*rP pr j*N at ho
    have h := abs_sub_le (f ⬝ᵥ (oldP hne j *ᵥ g)) (oForm (mP hne j) f g) 0
    simp only [sub_zero] at h
    linarith only [h,hd,ho,mul_le_mul_of_nonneg_right oldprice hN]
  have hh := VerifiedFold.Symmetric.comparison_form (hne.F2 j) hR h3' h24' _ hrec col f g hf hg href
  rw [ZMod.card] at hh
  have ht := hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcprice (inv_nonneg.mpr (Nat.cast_nonneg _))) hN)
  rw [dot_sum_smul,dot_sum_smul,hqeq] at ht
  unfold mixChg1
  rw [split_half,←mip_eq_sq,←mip_eq_sq]
  convert ht using 1 <;> ring_nf <;> rfl

def SkewComparisonPrimeForms (w : Target.Weil) : Prop :=
  ∀ b i, blockSite b = .inl i → ∀ (hne : MiddleNonempty (primes b)) j,
    SkewPrime (primes b) hne (foldComponents w hne) tPaper
      ((prices i).ℓ*rP (primes b) j+(prices i).aF*rP (primes b) j^2) j

theorem comparisonFolds_of_skew (w : Target.Weil) (A : LocalInputs) (h : SkewComparisonPrimeForms w) :
    ComparisonFoldBounds w A := comparisonFolds_of_forms w A
      (fun b i hb hne j => ⟨selected_symmetric w hb hne j,h b i hb hne j⟩)

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
