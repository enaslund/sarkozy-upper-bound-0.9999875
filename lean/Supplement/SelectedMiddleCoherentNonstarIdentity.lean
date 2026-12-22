module

public import Supplement.SelectedMiddleCoherentPositiveVerified
public import Sarkozy.L20Cap.StarsX1
public import Sarkozy.PositiveRoots.CoherentLeadingReal

/-! The sixteen-edge cross graph is the disjoint union of two eight-edge
rectangles. A star lies entirely in one rectangle. This gives an exact
three-term formula for its nonstar kernel. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.Labellings
open Sarkozy.SpectralD.StarMatrix

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private theorem rowcol (x y : Fin 6 → F) :
    let a := fun i j => crossD i j * chi (y j - x i)
    starPart6 x y =
      (∑ i, ((∏ j, (1 + a i j)) - 1)) +
      (∑ j, ((∏ i, (1 + a i j)) - 1)) - ∑ i, ∑ j, a i j := by
  dsimp only
  let a := fun i j => crossD i j * chi (y j - x i)
  have row (i : Fin 6) :
      ∑ S ∈ supports6, (∏ j ∈ S, crossD i j) * ∏ j ∈ S, chi (y j - x i) =
        (∏ j, (1+a i j)) - 1 - ∑ j, a i j := by
    rw [←sum_supports6]
    exact sum_congr rfl fun S _ => (prod_mul_distrib).symm
  have col (j : Fin 6) :
      ∑ S ∈ supports6, (∏ i ∈ S, crossD i j) * ∏ i ∈ S, chi (y j - x i) =
        (∏ i, (1+a i j)) - 1 - ∑ i, a i j := by
    rw [←sum_supports6]
    exact sum_congr rfl fun S _ => (prod_mul_distrib).symm
  unfold starPart6
  rw [sum_comm (s := supports6),sum_congr rfl fun i _ => row i,sum_congr rfl fun j _ => col j]
  change ∑ i, ∑ j, a i j + _ + _ = _
  simp only [sum_sub_distrib]
  rw [sum_comm (f := fun j i => a i j)]
  ring

set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
theorem star_rectangles (hm1 : quadraticChar F (-1) = -1) (x y : CoreT F × PairT F) :
    starPart6 (labels x) (labels y) =
      (Rk x.1 y.2 - 1 - Nrect x.1 y.2) + (Rk y.1 x.2 - 1 - Nrect y.1 x.2) := by
  obtain ⟨⟨C,hC⟩,⟨b,hb⟩⟩ := x
  obtain ⟨⟨D,hD⟩,⟨d,hd⟩⟩ := y
  rw [rowcol]
  simp [Fin.prod_univ_six, Fin.sum_univ_six, Fin.sum_univ_four, crossD, labels, emb, Rk, Nrect, Kz_four]
  rw [chi_sub_comm hm1 (D 0) b.1, chi_sub_comm hm1 (D 0) b.2,
    chi_sub_comm hm1 (D 1) b.1, chi_sub_comm hm1 (D 1) b.2,
    chi_sub_comm hm1 (D 2) b.1, chi_sub_comm hm1 (D 2) b.2,
    chi_sub_comm hm1 (D 3) b.1, chi_sub_comm hm1 (D 3) b.2]
  ring

theorem nonstar_rectangles (hm1 : quadraticChar F (-1) = -1) (x y : CoreT F × PairT F) :
    nonstar x y = Nrect x.1 y.2 + Nrect y.1 x.2 +
      (Rk x.1 y.2 - 1) * (Rk y.1 x.2 - 1) := by
  unfold nonstar Ksoft
  rw [star_rectangles hm1]
  ring

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent
