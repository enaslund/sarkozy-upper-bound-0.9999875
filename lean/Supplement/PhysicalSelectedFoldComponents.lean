module

public import Supplement.SelectedFoldComponentBound
public import Sarkozy.CompSharp.FoldGen

/-! The three selected repaired components have centered norm at most
1.9/√p. That ceiling pays the multi-prime terms in both comparison prices. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Finset Matrix Sarkozy.PrimeGram Sarkozy.SignedGram Sarkozy.SignedComponents Sarkozy.SignedDecomp
  Sarkozy.SignedEstimates Sarkozy.SignedDecompCrude Sarkozy.PartV Sarkozy.PartVLaws
  Sarkozy.MiddleComparison Sarkozy.BlockSpecPaper Sarkozy.CancellationSteps Sarkozy.FirstStagePaper
  Sarkozy.MainFinal2 Sarkozy.CompSharp

theorem selected_component (w : Target.Weil) {b : Blk} (hne : MiddleNonempty (primes b)) (c : Fin 3) (i) :
    CentredNorm (mP hne i) (compP hne (foldComponents w hne) c i) (19/10*rP (primes b) i) := by
  let p := primes b i
  let E := SignedEstimates.paperMiddleEstimates w b hne
  have h24 : 2^24 ≤ p := SignedEstimates.blockPrime_ge b i
  have hp : (16777216:ℝ) ≤ p := by exact_mod_cast h24
  have hp0 : 0 < (p:ℝ) := by linarith
  have h3 (j) : primes b j % 4 = 3 := (blockPrimes_mod_ge b j).1
  have h19 (j) : 19 ≤ primes b j := (by decide : 19 ≤ 16777216).trans (SignedEstimates.blockPrime_ge b j)
  obtain ⟨hR,h3',h19'⟩ := primeHyps h3 h19 i
  have h24' : 2^24 ≤ Fintype.card (ZMod p) := by rwa [ZMod.card]
  let C := foldComponents w hne
  have hcouple := compP_coupling hne C c
  refine centredNorm_of_form (mP_nonneg hne i) (fun a b => ((C i).law 0 c).nonneg _) (hcouple.row i)
    (hcouple.col i) (fun f g hf hg => ?_)
  have hcost := comp_diff hR h3' h19' (hne.F2 i) tPaper_nonneg tPaper_le_one c
    (E.toDC.nonneg i c) (E.toDC.bound i c) (E.hη1 i) (E.E i c).z f g hf hg
  have hmat := compP_blockComponents h3 h19 hne tPaper_nonneg tPaper_le_one
    E.toDC.M E.toDC.nonneg E.toDC.bound c i
  change compP hne C c i = _ at hmat
  rw [ZMod.card,SignedEstimates.Hcard_eq hR,ZMod.card] at hcost
  let η := 10/(p:ℝ)
  let M := Mbar p
  let d := deltaC η M * X1C p (SignedEstimates.e0 p) (Hp p) +
    4*M * X2C p (SignedEstimates.e0 p) (Hp p)
  let N := √(mip (mP hne i) f f)*√(mip (mP hne i) g g)
  have hN : 0 ≤ N := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  let a := ∑ x, ∑ y, f x*compP hne C c i x y*g y
  let v := E2 (Vk tPaper (compU c) (compV c)) f g
  have diff : |a-v| ≤ d*N := by
    dsimp only [a]
    rw [hmat]
    exact hcost
  have hpR : 0 ≤ (√(p:ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hκ : (1+tPaper)*d*(p:ℝ) ≤ 11/10 := κRec_le h24
  have hd : d ≤ 2*(p:ℝ)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ hp0]
    norm_num [tPaper] at hκ
    linarith
  have hu : |(compU c:ℝ)| ≤ 1 := by rcases compU_cases c with h | h <;> norm_num [h]
  have hv : |(compV c:ℝ)| ≤ 1 := by rcases compV_cases c with h | h <;> norm_num [h]
  have hraw := VerifiedFold.Component.raw_bound (hne.F2 i) hR h3' h24' tPaper_nonneg tPaper_le_one hu hv f g hf hg
  rw [ZMod.card] at hraw
  change |v| ≤ (181/100*(√(p:ℝ))⁻¹+20*(p:ℝ)⁻¹)*N at hraw
  have hroot := sqrt_ge4096 hp
  have hr : (p:ℝ)⁻¹ ≤ (√(p:ℝ))⁻¹/4096 := by
    rw [inv_le_iff_one_le_mul₀ hp0]
    have hz : √(p:ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
    rw [show (√(p:ℝ))⁻¹/4096*(p:ℝ) = √(p:ℝ)/4096 by
      nth_rw 2 [←Real.mul_self_sqrt hp0.le]; field_simp]
    linarith
  change |a| ≤ 19/10*(√(p:ℝ))⁻¹*N
  calc |a| = |(a-v)+v| := by rw [sub_add_cancel]
       _ ≤ _ := abs_add_le _ _
       _ ≤ _ := add_le_add diff hraw
       _ = (d+181/100*(√(p:ℝ))⁻¹+20*(p:ℝ)⁻¹)*N := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hd,hr,hpR]) hN

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
