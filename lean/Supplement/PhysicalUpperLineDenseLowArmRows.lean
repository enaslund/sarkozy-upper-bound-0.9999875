module
public import Supplement.PhysicalUpperLineDenseLowMixedForms
public import Sarkozy.SpectralD.WeilStars
public import Sarkozy.PartV.BlockLaw

/-! A row of the actual complete star kernel is a constant plus a sum of
one-sided Weil traces. A centred test therefore removes every opposite arm. -/
@[expose] public section
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Arms
open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralD.StarMatrix
open Sarkozy.Labellings Sarkozy.PartV Sarkozy.Recentering
variable {p : ℕ} [Fact p.Prime] {s : Bool}

def transpose (D : Insertion.Coeff) : Insertion.Coeff := fun i j=> -D j i

private noncomputable def edgeTerm (D : Insertion.Coeff) (x y : I→ZMod p) (i j : I) : ℝ :=
  (D i j:ℝ)*chiRe (y j-x i)

private theorem expansion (D : Insertion.Coeff) (x y : I→ZMod p) :
    High.star D x y =
      (∑ i,∑ j,edgeTerm D x y i j) +
      (∑ i,∑ S∈supports I, ∏ j∈S,edgeTerm D x y i j)+
      (∑ j,∑ S∈supports I, ∏ i∈S,edgeTerm D x y i j) := by
  unfold High.star softStarPart starPart edgeTerm
  rw [sum_comm (s:=supports I) (t:=univ)]
  simp only [prod_mul_distrib]

theorem flip (h3 : p%4=3) (D : Insertion.Coeff) (x y : I→ZMod p) :
    High.star (transpose D) x y=High.star D y x := by
  have e (i j) : edgeTerm (transpose D) x y i j=edgeTerm D y x j i := by
    simp only [edgeTerm,transpose,Rat.cast_neg]
    rw [show y j-x i=-(x i-y j) by abel,chiRe_neg (by omega : p≠2) h3 (x i-y j),neg_mul_neg]
  rw [expansion,expansion]
  simp_rw [e]
  rw [sum_comm (f:=fun i j=>edgeTerm D y x j i)]
  ring

private theorem rowConst (hn : (injLabellings (ZMod p) (G s)).Nonempty) (S : Finset I) (t : ZMod p) :
    (halfLaw hn).expect (fun y=>∏ j∈S,chiRe (y j-t))=(halfLaw hn).expect (fun y=>∏ j∈S,chiRe (y j)) := by
  have h:=graphLaw_expect_affine (halfGraph s) (chart_nonempty hn)
    (show quadraticChar (ZMod p) 1=1 from map_one _) (-t) (fun y=>∏ j∈S,chiRe (y j))
  simpa only [halfLaw,one_mul,sub_eq_add_neg] using h

private theorem columnTrace (hn : (injLabellings (ZMod p) (G s)).Nonempty) (S : Finset I) (j : I) (x : I→ZMod p) :
    (halfLaw hn).expect (fun y=>∏ i∈S,chiRe (y j-x i))=starMean S x := by
  have h:=graphLaw_vertex_uniform (halfGraph s) (chart_nonempty hn) j (fun t=>∏ i∈S,chiRe (t-x i))
  rw [h,FiniteLaw.expect_uniform]
  simp [starMean,starKer,ZMod.card,div_eq_inv_mul,mul_sum]

noncomputable def arm (D : Insertion.Coeff) (x : I→ZMod p) : ℝ :=
  ∑ j,∑ S∈supports I, (∏ i∈S,(D i j:ℝ))*starMean S x

theorem row (hn : (injLabellings (ZMod p) (G s)).Nonempty) (D : Insertion.Coeff) :
    ∃ c : ℝ,∀ x : I→ZMod p,(halfLaw hn).expect (High.star D x)=c+arm D x := by
  let μ:=halfLaw hn
  let C := fun (S : Finset I)=>μ.expect (fun y=>∏ j∈S,chiRe (y j))
  refine ⟨(∑ i,∑ j,(D i j:ℝ)*C {j})+(∑ i,∑ S∈supports I,(∏ j∈S,(D i j:ℝ))*C S),?_⟩
  intro x
  have sterm (i j) : μ.expect (fun y=>edgeTerm D x y i j)=(D i j:ℝ)*C {j} := by
    have h:=rowConst hn {j} (x i)
    simp only [prod_singleton] at h ⊢
    unfold edgeTerm
    rw [FiniteLaw.expect_const_mul,h]
    simp [C,μ]
  have lterm (i) (S : Finset I) : μ.expect (fun y=>∏ j∈S,edgeTerm D x y i j)=(∏ j∈S,(D i j:ℝ))*C S := by
    simp only [edgeTerm,prod_mul_distrib,FiniteLaw.expect_const_mul,rowConst,μ,C]
  have rterm (j) (S : Finset I) : μ.expect (fun y=>∏ i∈S,edgeTerm D x y i j)=(∏ i∈S,(D i j:ℝ))*starMean S x := by
    simp only [edgeTerm,prod_mul_distrib,FiniteLaw.expect_const_mul,columnTrace,μ]
  change μ.expect _=_
  rw [show High.star D x= _ from funext (expansion D x)]
  simp only [FiniteLaw.expect_add,ExtractionK.cmp_expect_sum,sterm,lterm,rterm,arm]

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Arms
