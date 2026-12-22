module

public import Supplement.PhysicalSelectedFiniteUpperMiddleExcessPrices

/-! The original prices on all 33 physical pieces leave a small fraction
of constant diagonals in each polarity after the raw skew allocation. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper.MiddleExcess

open Finset Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.BlockSpecPaper
  Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production Sarkozy.Structured Sarkozy.Comparison
  Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.Variance
  Sarkozy.FirstStagePaper Sarkozy.TheoremCBlock Sarkozy.PartVRecords Sarkozy.Labellings Sarkozy.MiddleRecords
  Sarkozy.SignedComponents Sarkozy.MiddleComparison Sarkozy.MiddleRefinement ChosenMiddle
open Classical
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024
set_option maxRecDepth 16384
set_option maxHeartbeats 700000

private theorem row_limits : ∀i : Fin 33,
    let w := CompletionData.record i
    10 ≤ w.vR ∧ 5 ≤ w.wD ∧ w.wC ≤ 90 ∧ w.vC ≤ 12 ∧
      (5/4:ℚ) ≤ value (ChosenMiddle.rows i).foldLead ∧ 0 ≤ value (ChosenMiddle.rows i).foldRem := by
  decide +kernel

private theorem constant_controls {b r : ℝ} (hb : 4000^2 ≤ b) (hr : r=1/√b) :
    0 < r ∧ r ≤ 1/4000 ∧ r^2/(1-1/b)^2 ≤ 4*r^2 ∧ r/(1-1/b) ≤ 2*r := by
  have bp : 0 < b := by linarith
  have sr : 4000 ≤ √b := Real.le_sqrt_of_sq_le hb
  have rp : 0 < r := hr ▸ one_div_pos.mpr (Real.sqrt_pos.mpr bp)
  have rm : r ≤ 1/4000 := hr ▸ one_div_le_one_div_of_le (by norm_num) sr
  have ib : 1/b ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have dp : 0 < 1-1/b := by linarith
  have inv : 1/(1-1/b) ≤ 2 := (div_le_iff₀ dp).mpr (by linarith)
  have two := mul_le_mul_of_nonneg_left inv rp.le
  have four := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (one_div_pos.mpr dp).le inv 2) (sq_nonneg r)
  refine ⟨rp,rm,?_,?_⟩
  · rw [div_pow,one_pow,mul_one_div,show (2:ℝ)^2=4 by norm_num] at four
    exact four.trans_eq (mul_comm _ _)
  · rw [mul_one_div] at two
    exact two.trans_eq (mul_comm _ _)

theorem physical_fraction {b : Blk} (i : Fin 33) (hs : blockSite b=.inl i)
    (hne : MiddleNonempty (primes b)) (ρ : FiniteLaw (ZMod 6 × Fin 2 → PartV.BlockLabel (primes b)))
    (C : FoldComponents (primes b) hne) :
    let r := 1/√(blockLeast b:ℝ)
    let κ := prices i
    let R := (ofFoldM (primes b) (classThree_blockPrimes b) hne ρ (pieceWeights i) (pieceInputs i)
      (by positivity : 0 ≤ r) (firstInputs.bmin b) C MainFinal2.tPaper MainFinal2.tPaper_nonneg
      MainFinal2.tPaper_le_one (firstInputs.bmin b) κ.sF κ.aF κ.ℓ κ.sE κ.aE).toReplacements
    ∀e : ChangeType,(∀t,0 ≤ price R e t) ∧
      (∑t∈middleConstantTags,price R e t)/(∑t,price R e t) ≤ 205/1000000 := by
  intro r κ R
  let D := middleFrame (primes b) hne ρ (pieceWeights i) (pieceInputs i)
    (by positivity : 0 ≤ r) (firstInputs.bmin b) (classThree_blockPrimes b)
  have bfloor : (4000:ℝ)^2 ≤ (blockLeast b:ℝ) := by
    exact_mod_cast (le_trans (by decide : 4000^2 ≤ 2^24) (two_pow_24_le_blockLeast b))
  obtain ⟨rp,rm,cs,ca⟩ := constant_controls bfloor (rfl : r=1/√(blockLeast b:ℝ))
  obtain ⟨vR,wD,wC,vC,lead,rem₀⟩ := row_limits i
  have lead' : (5/4:ℝ) ≤ κ.ℓ := by
    have h := (Rat.cast_le (K:=ℝ)).mpr lead
    push_cast at h
    exact h
  have rem' : 0 ≤ κ.aF := (by exact_mod_cast rem₀ : (0:ℝ) ≤ (value (ChosenMiddle.rows i).foldRem:ℝ))
  have ae : 1 ≤ κ.aE := (by exact_mod_cast (pieceResourceGates i).2.2.2.2.2 : (1:ℝ) ≤ (value (ChosenMiddle.rows i).matchSkew:ℝ))
  let z := D.P⁻¹*(D.W.w .D*r)
  have zn : 0 ≤ z := mul_nonneg (inv_nonneg.mpr D.P_pos.le) (mul_nonneg (D.W.w_nonneg _) rp.le)
  have zz : armMass D=z*r := by change D.P⁻¹*(D.W.w .D*r^2)=D.P⁻¹*(D.W.w .D*r)*r;ring
  have hf (j : Fin 2) : (5/4:ℝ)*armMass D ≤ R.piT (.inl (.inl j)) .skew := by
    have pay : κ.ℓ*r+κ.aF*r^2 ≤ R.N (.inl j) .skew := le_max_right _ _
    have n := (mul_le_mul_of_nonneg_right lead' rp.le).trans ((le_add_of_nonneg_right (mul_nonneg rem' (sq_nonneg _))).trans pay)
    have prod := mul_le_mul_of_nonneg_left n zn
    rw [zz]
    change (5/4)*(z*r) ≤ D.P⁻¹*(D.W.w .D*r^1)*R.N (.inl j) .skew
    rw [pow_one]
    change (5/4)*(z*r) ≤ z*R.N (.inl j) .skew
    linarith only [prod]
  have hm (j : Fin 2) : armMass D ≤ R.piT (.inl (.inr (.inl j))) .skew := by
    have pay : κ.aE*r ≤ R.N (.inr (.inl j)) .skew := le_max_right _ _
    have n := (le_mul_of_one_le_left rp.le ae).trans pay
    rw [zz]
    change z*r ≤ D.P⁻¹*(D.W.w .S*r^1)*R.N (.inr (.inl j)) .skew
    rw [pow_one,show D.W.w .S=D.W.w .D by rfl]
    exact mul_le_mul_of_nonneg_left n zn
  have start := siteStart_le_blockLeast b
  rw [hs] at start
  have hN := selected_nonfold i start hne ρ (pieceWeights i) (pieceInputs i) rp.le rfl C
  intro e
  refine ⟨price_nonneg R hf hm e,?_⟩
  apply fraction R rm rp _ _ _ _ hf hm (fun k => (hN.2.2.2.1 k).trans cs) (fun k => (hN.2.2.2.2 k).trans ca) e
  · change (10:ℝ) ≤ ((CompletionData.record i).vR:ℝ)
    exact_mod_cast vR
  · change (5:ℝ) ≤ ((CompletionData.record i).wD:ℝ)
    exact_mod_cast wD
  · change ((CompletionData.record i).wC:ℝ) ≤ 90
    exact_mod_cast wC
  · change ((CompletionData.record i).vC:ℝ) ≤ 12
    exact_mod_cast vC

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper.MiddleExcess
