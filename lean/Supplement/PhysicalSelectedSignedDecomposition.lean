module

public import Supplement.SelectedSignedPinnedSchur
public import Supplement.PhysicalCenteredPrimeGrams

/-! Signed kernel decomposition on the selected middle records. The
asymmetric row and column bounds give a removed-query coefficient of 5/3. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Finset Matrix Sarkozy.PrimeGram Sarkozy.SignedGram Sarkozy.SignedComponents Sarkozy.SignedDecomp
  Sarkozy.SignedEstimates Sarkozy.SignedDecompCrude Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVLaws
  Sarkozy.MiddleComparison Sarkozy.BlockSpecPaper Sarkozy.CancellationSteps Sarkozy.FirstStagePaper
  Sarkozy.MainFinal2 Sarkozy.MiddleRecords

theorem record_form (w : Target.Weil) {b : Blk} (hne : MiddleNonempty (primes b)) (i) :
    RecordForm (hne.F2 i) (∑ c, signedCoef tPaper c • compP hne (foldComponents w hne) c i)
      tPaper (κRec (primes b i)) := by
  let E := SignedEstimates.paperMiddleEstimates w b hne
  let p := primes b i
  have h3 (j) : primes b j % 4 = 3 := (blockPrimes_mod_ge b j).1
  have h19 (j) : 19 ≤ primes b j := (by decide : 19 ≤ 16777216).trans (SignedEstimates.blockPrime_ge b j)
  obtain ⟨hR,h3',h19'⟩ := primeHyps h3 h19 i
  have hN (a a') : (∑ c, signedCoef tPaper c • compP hne (foldComponents w hne) c i) a a' =
      ∑ c, signedCoef tPaper c * (repairInput hR h3' h19' (hne.F2 i) tPaper_nonneg tPaper_le_one
        c).repair (E.toDC.M i c) (a,a') := by
    rw [Matrix.sum_apply]
    apply sum_congr rfl
    intro c _
    rw [Matrix.smul_apply,smul_eq_mul]
    congr 1
    exact congrFun (congrFun (CompSharp.compP_blockComponents h3 h19 hne tPaper_nonneg tPaper_le_one
      E.toDC.M E.toDC.nonneg E.toDC.bound c i) a) a'
  have ht := recordForm_of hR h3' h19' (hne.F2 i) tPaper_nonneg tPaper_le_one
    (fun c => E.toDC.M i c) (fun c => E.toDC.nonneg i c) (fun c => E.toDC.bound i c)
    (E.hη i) (E.hη1 i) (fun c => (E.E i c).z) (Mb := Mc (E.η i) (E.e i)) (fun _ => le_refl _) hN
  rw [ZMod.card,SignedEstimates.Hcard_eq hR,ZMod.card] at ht
  exact ht

private theorem improved_remainder (p : ℕ) [Fact p.Prime] (hp24 : 2^24 ≤ p) :
    esgND (p:ℝ)⁻¹ (√(p:ℝ))⁻¹ (e0 p) (gammaW (F := ZMod p))
      (κRec p) (nT p) (4*(2-tPaper)) ≤ 15 := by
  have hp : (16777216:ℝ) ≤ p := by exact_mod_cast hp24
  have hp0 : (0:ℝ)<p := by linarith
  have h7 : (7:ℝ) ≤ Fintype.card (ZMod p) := by rw [ZMod.card]; linarith
  have hG := gammaW_le (F := ZMod p) h7
  rw [ZMod.card] at hG
  have he := SignedEstimates.e0_nonneg (by linarith : (5:ℝ) ≤ p)
  have he1 := SignedEstimates.e0_lt_one (by linarith : (10:ℝ) ≤ p)
  have hA : 0 ≤ 6*(DgC (e0 p)/(p:ℝ)⁻¹)*(√(p:ℝ))⁻¹ := by
    have := DgC_nonneg he
    positivity
  have hG' := mul_le_mul_of_nonneg_left hG hA
  have hq : (p:ℝ)⁻¹ ≤ 1/4 := by rw [one_div]; apply inv_anti₀ (by norm_num); linarith
  have hq0 : 0 ≤ (p:ℝ)⁻¹ := inv_nonneg.mpr hp0.le
  have hZ : (1-(p:ℝ)⁻¹)*(1-2*(p:ℝ)⁻¹) ≤ 1 :=
    (mul_le_mul (by linarith : 1-(p:ℝ)⁻¹ ≤ 1) (by linarith : 1-2*(p:ℝ)⁻¹ ≤ 1)
      (by linarith) (by norm_num)).trans_eq (one_mul _)
  have hk : 6+4*(2-tPaper) ≤ kRQ p := by
    unfold kRQ
    rw [le_div_iff₀ (mul_pos (by linarith) (by linarith))]
    have := mul_le_mul_of_nonneg_left hZ (by norm_num [tPaper] : 0 ≤ 6+4*(2-tPaper))
    norm_num [tPaper] at this ⊢
    linarith
  have hs : (nT p+4*(2-tPaper))/(1-e0 p)+6 ≤ (nT p+kRQ p)/(1-e0 p) := by
    rw [le_div_iff₀ (by linarith),add_mul,div_mul_cancel₀ _ (by linarith)]
    linarith
  have h21 := esgCrude_le hp24
  unfold esgCrude esgND at h21
  unfold esgND
  linarith

private theorem sharp_remainder (p : ℕ) [Fact p.Prime] (hp : 2^24 ≤ p) :
    esgND (p:ℝ)⁻¹ (√(p:ℝ))⁻¹ (e0 p) (gammaW (F := ZMod p))
      (κRec p) (nT p) (5/3) ≤ 10 := by
  have hp' : (16777216:ℝ) ≤ p := by exact_mod_cast hp
  have he := SignedEstimates.e0_nonneg (by linarith : (5:ℝ) ≤ p)
  have he' := SignedEstimates.e0_lt_one (by linarith : (10:ℝ) ≤ p)
  have h : (nT p+5/3)/(1-e0 p)+5 ≤ (nT p+4*(2-tPaper))/(1-e0 p) := by
    rw [le_div_iff₀ (by linarith),add_mul,div_mul_cancel₀ _ (by linarith)]
    norm_num [tPaper]
    linarith
  have old := improved_remainder p hp
  unfold esgND at old ⊢
  linarith

theorem signed_decomposition (w : Target.Weil) {b : Blk} (hne : MiddleNonempty (primes b)) (i) :
    NewDecomp (mP hne i) (∑ c, signedCoef tPaper c • compP hne (foldComponents w hne) c i)
      tPaper 10 := by
  let p := primes b i
  have h3 (j) : primes b j % 4 = 3 := (blockPrimes_mod_ge b j).1
  have h19 (j) : 19 ≤ primes b j := (by decide : 19 ≤ 16777216).trans (SignedEstimates.blockPrime_ge b j)
  obtain ⟨hR,h3',h19'⟩ := primeHyps h3 h19 i
  have hn := nonstarBound_tensor (F := ZMod p) hR h3' h19' tPaper
  rw [ZMod.card] at hn
  have h := newDecomp_of_inputs (hne.F2 i) hR h3' h19' tPaper_nonneg tPaper_le_one
    (nT_nonneg p (h19 i)) (by norm_num : (0:ℝ) ≤ 5/3) (record_form w hne i)
    hn (VerifiedFold.Pinned.signed_removed_sharp hR h3' (by rw [ZMod.card]; exact SignedEstimates.blockPrime_ge b i))
  rw [ZMod.card] at h
  exact newDecomp_mono h (sharp_remainder p (SignedEstimates.blockPrime_ge b i))

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
