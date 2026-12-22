module

public import Supplement.SelectedMiddleCoherentPinClasses

/-! Apply the signed incident extension count to each of the twenty pin
strata with its own coherent multiplier. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Pin
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.Labellings
open Sarkozy.PartV Sarkozy.PartV.CoherentDictionary Sarkozy.Extraction
variable {p : ℕ} [Fact p.Prime]

noncomputable def extProduct (Q : ℝ) (i j : Fin 6) :=
  ∏ l ∈ univ.erase i, (1+coarseError (collisionT G6 D20Z balancedOrd i j l) Q 12)
noncomputable def singleCost (x : Fin 6→ZMod p) :=
  ((p:ℝ)*collisionLint G6 p 6)⁻¹*
    ∑ i, ∑ j, ((price i j:ℝ)*collisionAlphaTilde G6 D20Z x i j)*extProduct p i j

theorem single_row (hp : 2^45≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) G6).Nonempty) (x : Fin 6→ZMod p) (hx : x∈injLabellings (ZMod p) G6) :
    (graphLaw G6 hn).expect (fun y => collisionKernel1 D20Z x y*weight x y) ≤ singleCost x := by
  let L := (injLabellings (ZMod p) G6)
  let A := fun (y : Fin 6→ZMod p) (i j : Fin 6) => if y i=x j ∧ ∀ l,l≠i → y l ∉ univ.image x then collisionKernel D20Z x y else 0
  have inject {z : Fin 6→ZMod p} (hz : z∈L) : Function.Injective z := by
    intro i j h; exact ((mem_injLabellings_iff_feasible G6 z).mp hz).1 i (mem_univ _) j (mem_univ _) h
  have hN : (0:ℝ)<L.card := by exact_mod_cast card_pos.mpr hn
  have hm1 := JointRows.PaleyGauss.chi_neg_one h3
  have q64 : (64:ℝ) ≤ Fintype.card (ZMod p) := by rw [ZMod.card]; exact_mod_cast (show 64≤p by omega)
  have hstr (i j : Fin 6) : ∑ y ∈ L, A y i j ≤
      ((p:ℝ)*collisionLint G6 p 6)⁻¹*(collisionAlphaTilde G6 D20Z x i j*extProduct p i j)*L.card := by
    by_cases hg : collisionGamma G6 D20Z i j
    · have z := collision_stratum_ratio_incident w G6 D20Z balanced_signs balancedOrd balancedOrd_spec x (inject hx)
        (show Fintype.card (Fin 6)≤6 by simp) (SanityX1.coarseError_G6_lt q64) i j
      simp only [ZMod.card] at z
      have eq : collisionAlphaTilde G6 D20Z x i j=collisionAlpha G6 D20Z x i j := ite_eq_left hg
      rw [eq]; convert z using 1 <;> norm_num [A,L,extProduct]
    · have off : ∑ y ∈ L,A y i j=0 := sum_eq_zero (fun y hy => by
        unfold A; split_ifs with h
        · exact collision_signed_vanish G6 D20Z balanced_signs hm1 hx hy h.1 hg
        · rfl)
      rw [off,show collisionAlphaTilde G6 D20Z x i j=0 from ite_eq_right hg]; simp
  have per (y : Fin 6→ZMod p) (hy : y∈L) (i j : Fin 6) :
      A y i j*weight x y ≤ (price i j:ℝ)*A y i j := by
    dsimp only [A]; split_ifs with h
    · by_cases hg : collisionGamma G6 D20Z i j
      · rw [mul_comm (collisionKernel _ _ _)]
        exact mul_le_mul_of_nonneg_right (single_weight hp w x y (inject hx) (inject hy) i j hg h.1 h.2)
          (collisionKernel_nonneg ..)
      · rw [collision_signed_vanish G6 D20Z balanced_signs hm1 hx hy h.1 hg]; simp
    · simp
  have strat (y : Fin 6→ZMod p) (hy : y∈L) :
      collisionKernel1 D20Z x y*weight x y ≤ ∑ i, ∑ j, (price i j:ℝ)*A y i j := by
    have w0 : 0 ≤ weight x y := by unfold weight coherentWeight; positivity
    apply (mul_le_mul_of_nonneg_right (collisionKernel1_le_sum D20Z x y (inject hy)) w0).trans
    simp only [sum_mul]
    apply sum_le_sum; intro i _; apply sum_le_sum; intro j _
    by_cases hit : y i=x j ∧ ∀ l,l≠i → y l ∉ univ.image x <;> simpa only [A,hit,ite_true,ite_false] using per y hy i j
  rw [coverRow_expect_graphLaw,div_le_iff₀ hN]
  apply (sum_le_sum strat).trans
  rw [sum_comm]
  calc _ = ∑ i, ∑ j, (price i j:ℝ)*∑ y∈L, A y i j := by
              refine sum_congr rfl fun i _ => ?_
              rw [sum_comm]; simp only [mul_sum]
       _ ≤ ∑ i, ∑ j, (price i j:ℝ)*(((p:ℝ)*collisionLint G6 p 6)⁻¹*(collisionAlphaTilde G6 D20Z x i j*extProduct p i j)*L.card) :=
              sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hstr i j) (Nat.cast_nonneg _)
       _ = _ := by
              unfold singleCost
              simp only [mul_sum,sum_mul]
              exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by ring))

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Pin
