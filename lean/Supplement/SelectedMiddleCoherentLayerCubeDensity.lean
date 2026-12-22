module

public import Supplement.SelectedMiddleCoherentLayerCollisionChart
public import Sarkozy.PositiveRoots.CoherentDiagonalMaps

/-! The full physical six-label half law has density at most 65 against the
independent six-label cube. The sequential count uses the actual six degrees
0,0,1,1,2,2, so the leading density is 64. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer
open Finset Sarkozy.Labellings Sarkozy.BlockAdapter Sarkozy.SpectralD Sarkozy.MiddlePrimeInputs
open Sarkozy.Cuts Sarkozy.Recentering

private noncomputable def halfDegrees : Finset L21.Half → List L21.Half → List ℕ
  | _, [] => []
  | A,i::xs => nbrCount L21.cut.halfGraph A i::halfDegrees (insert i A) xs

private noncomputable def order := (List.finRange 6).map L21.v

private theorem degrees : halfDegrees ∅ order=[0,0,1,1,2,2] := by decide +kernel

private theorem lower_eq (p : ℕ) (A : Finset L21.Half) (l : List L21.Half) :
    lowerProd L21.cut.halfGraph p 6 A l=((halfDegrees A l).map (stepLower p 6)).prod := by
  induction l generalizing A with
  | nil => rfl
  | cons i l ih => simp only [lowerProd,halfDegrees,List.map_cons,List.prod_cons,ih]

private theorem degree_floor {p : ℕ} (hp : 2^24≤p) {i : ℕ} (hi : i≤2) :
    (999/1000:ℝ)*(p:ℝ)/2^i ≤ stepLower p 6 i := by
  have pc : (2^24:ℝ)≤p := by exact_mod_cast hp
  unfold stepLower
  apply LE.le.trans _ (le_max_right _ _)
  interval_cases i <;> norm_num [softError,gradedA,gradedB] <;> linarith only [pc]

theorem physical_cube_density (p : ℕ) [Fact p.Prime] (hp : 2^24≤p) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) (b : L21.Half→ZMod p) :
    (L21.cut.halfLaw hn).weight b ≤ 65*(FiniteLaw.uniform (L21.Half→ZMod p)).weight b := by
  have pc : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have upper := lowerProd_le_card_inj w L21.cut.halfGraph (show Fintype.card L21.Half≤6 by decide +kernel)
    order (by decide +kernel) (by decide +kernel)
  rw [ZMod.card,lower_eq,degrees] at upper
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at upper
  let a : ℝ := 999/1000*(p:ℝ)
  have ha : 0≤a := by dsimp [a];positivity
  have e (i : ℕ) (hi : i≤2) : a/2^i ≤ stepLower p 6 i := degree_floor hp hi
  have n (i : ℕ) : 0 ≤ stepLower p 6 i := le_max_left _ _
  have n0 := n 0
  have n1 := n 1
  have n2 := n 2
  have cs : (p:ℝ)^6/65 ≤ (injLabellings (ZMod p) L21.cut.halfGraph).card := by
    apply LE.le.trans _ upper
    calc _ ≤ a/2^0*(a/2^0*(a/2^1*(a/2^1*(a/2^2*(a/2^2))))) := by
            dsimp [a]; nlinarith only [pow_nonneg pc.le 6]
         _ ≤ _ := by gcongr <;> exact e _ (by decide)
  have c6 : Fintype.card L21.Half=6 := by decide +kernel
  simp only [FiniteLaw.uniform,Fintype.card_fun,ZMod.card,c6,Nat.cast_pow]
  change (if b ∈ injLabellings (ZMod p) L21.cut.halfGraph then 1/((injLabellings (ZMod p) L21.cut.halfGraph).card:ℝ) else 0) ≤ _
  split
  · have cnt : 0<((injLabellings (ZMod p) L21.cut.halfGraph).card:ℝ) := by exact_mod_cast (L21.cut.half_nonempty hn).card_pos
    rw [←div_eq_mul_inv,div_le_div_iff₀ cnt (pow_pos pc 6)]
    linarith only [cs]
  · positivity

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer
