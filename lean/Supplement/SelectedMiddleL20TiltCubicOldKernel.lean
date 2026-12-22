module

public import Supplement.SelectedMiddleL20TiltCubicOldRemainder
public import Sarkozy.SpectralD.StarMatrixReal

/-! Identification of the old signed 6-by-6 star kernel with the two oriented
eight-edge rectangles, up to terms depending only on one core. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
open Finset Sarkozy.L20Cap Sarkozy.Labellings Sarkozy.PositiveRoots Sarkozy.SpectralD
open Sarkozy.SpectralD.StarMatrix

private theorem all_subsets (f : Fin 6→ℝ) :
    (∑ S ∈ supports (Fin 6),∏ i∈S,f i)=(∏ i,(1+f i))-1-∑ i,f i := by
  let single : Fin 6→Finset (Fin 6) := fun i=>{i}
  have part : (univ : Finset (Finset (Fin 6)))=({∅} ∪ univ.image single)∪supports (Fin 6) := by decide +kernel
  have d : Disjoint ({∅} ∪ univ.image single) (supports (Fin 6)) := by decide +kernel
  have e : Disjoint {∅} (univ.image single) := by decide +kernel
  have prod := Finset.prod_one_add (f:=f) (univ : Finset (Fin 6))
  rw [powerset_univ,part,sum_union d,sum_union e,sum_singleton,prod_empty,
    sum_image (by intro i _ j _ ij; exact singleton_injective ij)] at prod
  simp only [single,prod_singleton] at prod
  linarith only [prod]

private theorem star_formula {p : ℕ} [Fact p.Prime] (D : Fin 6→Fin 6→ℝ) (x y : Fin 6→ZMod p) :
    let a := fun i j => D i j*Sarkozy.SpectralC.chiRe (y j-x i)
    softStarPart D x y=(∑ i,∏ j,(1+a i j))+(∑ j,∏ i,(1+a i j))-12-∑ i,∑ j,a i j := by
  dsimp only
  let a := fun i j => D i j*Sarkozy.SpectralC.chiRe (y j-x i)
  unfold softStarPart starPart
  simp only [←prod_mul_distrib]
  change (∑ i, ∑ j, a i j) + (∑ i, ∑ S∈supports (Fin 6), ∏ j∈S, a i j)+
      (∑ S∈supports (Fin 6), ∑ j, ∏ i∈S,a i j)=_
  rw [Finset.sum_comm (s:=supports (Fin 6)) (t:=univ)]
  simp only [all_subsets,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  rw [Finset.sum_comm (f:=fun j i=>a i j)]
  ring

/-- The row constant left after centering the rectangle star. -/
noncomputable def oldRowShift {p : ℕ} [Fact p.Prime] (c : CoreT (ZMod p)) :=
  2*Kbar c.val-2-4*(p:ℝ)⁻¹

theorem old_kernel_split {p : ℕ} [Fact p.Prime] (hp : p≠2) (h3 : p%4=3)
    (x y : CoreT (ZMod p)×PairT (ZMod p)) :
    softStarPart D20 (labels x) (labels y)=
      CoherentFrame.rectangleStar x.1 y.2+CoherentFrame.rectangleStar y.1 x.2+
        oldRowShift x.1+oldRowShift y.1 := by
  rw [star_formula,CoherentFrame.rectangleStar_exact hp,CoherentFrame.rectangleStar_exact hp]
  dsimp only
  have rev (i : Fin 4) (z : ZMod p) : chi (y.1.val i-z) = -chi (z-y.1.val i) :=
    chi_sub_comm (JointRows.PaleyGauss.chi_neg_one h3) _ _
  unfold oldRowShift
  simp [Fin.prod_univ_succ,Fin.sum_univ_six,Fin.sum_univ_four,D20,D20Z,labels,emb,Kz,sgn,
    show Sarkozy.SpectralC.chiRe (p:=p)=chi from rfl]
  simp only [rev]
  ring

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.LinearChamber
