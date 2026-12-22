module

public import Supplement.PhysicalSelectedJointUniformVariance
public import Supplement.PhysicalSelectedJointCompanions

/-! Numerical endpoints of the Section 22 root-half comparison on every
selected uniform-root piece. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Finset Sarkozy.PartV Sarkozy.SignedDecomp Sarkozy.TheoremC Sarkozy.ClassData Sarkozy.MainAnchor Sarkozy.PaperNumbers Sarkozy.FirstStagePaper
  Sarkozy.BlockAdapter Sarkozy.BlockSpecPaper Sarkozy.SignedComponents Sarkozy.Recentering Sarkozy.Variance
  Sarkozy.Variance.RootMarginal Sarkozy.RecordInduction.MiddleRoot.L20.Completions

noncomputable def uniformPieceMaximum (i : Fin 33) : ℝ := (Rp (q (XQ i)) (rX i:ℝ))^(nX i)
noncomputable def uniformPieceChi (i : Fin 33) : ℝ := (1+chiBar (q (XQ i)) (rX i:ℝ))^(nX i)-1

private theorem ss : ∀ i : Fin 33,64 ≤ sX i := by decide +kernel
private theorem piece_factors (i : Fin 33) : LowerFactors (q (XQ i)) (rX i:ℝ) := by
  obtain ⟨h24,_,_,_⟩ := table_check i
  have h4 : (4096:ℝ)≤XQ i := by exact_mod_cast (show 4096≤2^24 by decide).trans h24
  have hx : (0:ℝ)<XQ i := lt_of_lt_of_le (by norm_num) h4
  have hs : (64:ℝ)≤ sX i := by exact_mod_cast ss i
  rw [rX]; push_cast
  apply rootMarginal_lowerFactors_mono (q':=1/4096) (r':=1/64) (one_div_pos.mpr hx)
    (by positivity) (one_div_le_one_div_of_le (by norm_num) h4) (one_div_le_one_div_of_le (by norm_num) hs)
  norm_num [LowerFactors,upsTimes,aP,upsPlus,upsMinus]

private theorem root_uniform (i : Fin 33) (hi : i.val<26) : root i=.uniform := by
  have hh := (by decide +kernel : ∀ k : Fin 33,k.val<26 → pieceRoot k=.uniform) i hi
  simp [root,hh]

/-- At every one of the first 26 pieces, the quoted endpoints for both
old folds bound the actual finite 36-slot density maximum and chi-square. -/
theorem physical_uniform_piece {b : Blk} {i : Fin 33} (hs : blockSite b=.inl i) (hi : i.val<26)
    (hn : MiddleNonempty (primes b)) (w : Target.Weil) (ao : Target.AhlgrenOno) (j : Fin 2) :
    rootFoldMaximum (primes b) hn (root i) j ≤ uniformPieceMaximum i ∧
    chiSq (rootHalfLaw (primes b) hn (root i) j).weight (foldHalfLaw (primes b) hn j).weight ≤ uniformPieceChi i := by
  obtain ⟨h24,_,_,hE⟩ := table_check i
  let pr := primes b
  have hpX (k) : XQ i≤pr k := (blockPrimes_mem_piece hs k).1
  have h3 (k) : pr k%4=3 := (blockPrimes_mod_ge b k).1
  have h4 (k) : 4096≤pr k := (show 4096≤2^24 by decide).trans (h24.trans (hpX k))
  have hx : (0:ℝ)<XQ i := by exact_mod_cast (show 0<2^24 by decide).trans_le h24
  have hqX : 0<q (XQ i) := by unfold q; positivity
  have hrX : 0≤(rX i:ℝ) := by unfold rX; push_cast; positivity
  have hp (k) : (0:ℝ)<pr k := hx.trans_le (by exact_mod_cast hpX k)
  have hq (k) : 0<q (pr k) := one_div_pos.mpr (hp k)
  have hr (k) : 0≤r (pr k) := one_div_nonneg.mpr (Real.sqrt_nonneg _)
  have hqq (k) : q (pr k)≤q (XQ i) := one_div_le_one_div_of_le hx (by exact_mod_cast hpX k)
  have hbp (k) : (blockLeast b:ℝ) ≤ pr k := by exact_mod_cast blockLeast_le b k
  have hXb : (XQ i:ℝ)≤blockLeast b := by
    obtain ⟨k,hk⟩ := blockLeast_mem b; rw [←hk]; exact_mod_cast hpX k
  obtain ⟨hsr,hrx⟩ := scale_bounds i (blockScale_pos b).le (blockScale_sq_mul b) hbp hXb
  have hrr (k) : r (pr k)≤(rX i:ℝ) := by simpa only [r,one_div,PrimeGram.rP] using (hsr k).trans hrx
  have hbud : ∑ k,Real.log (pr k:ℝ)≤570 := middleBudget_real ▸ (paperCell_budget b).1 i hs
  have hc := card_le_of_budget (show 2 ≤ XQ i from (by decide : 2≤2^24).trans h24) hpX hbud hE
  rw [root_uniform i hi]
  refine ⟨(physical_uniform_block_range pr hn h4 h3 w j).trans ?_,(physical_uniform_block_chiSq pr hn h4 h3 w ao j).trans ?_⟩
  · exact prod_le_pow_of_le (fun k => rootMarginal_Rp_ge_one (hq k) (hr k) (factors (h4 k)))
      (fun k => rootMarginal_Rp_mono (hq k) (hr k) (hqq k) (hrr k) (piece_factors i))
      (rootMarginal_Rp_ge_one hqX hrX (piece_factors i)) hc
  · exact chiSq_prod_le_pow (fun k => rootMarginal_chiBar_nonneg (hq k) (hr k) (factors (h4 k)))
      (fun k => rootMarginal_chiBar_mono (hq k) (hr k) (hqq k) (hrr k) (piece_factors i))
      (rootMarginal_chiBar_nonneg hqX hrX (piece_factors i)) hc

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
