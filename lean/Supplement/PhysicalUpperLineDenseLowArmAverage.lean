module
public import Supplement.PhysicalUpperLineDenseLowArmPrices
import all Supplement.PhysicalUpperLineDenseLowArmRows

/-! Both orientations of the physical star mean, with the singleton term integrated exactly. -/
@[expose] public section
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Arms
open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.SpectralD.StarMatrix
open Sarkozy.Labellings Sarkozy.PartV Sarkozy.Recentering
variable {p : ℕ} [Fact p.Prime] {s : Bool}

private noncomputable def colKernel (D : Insertion.Coeff) (x y : I→ZMod p) : ℝ :=
  ∑ j,∑ S∈supports I, ∏ i∈S,edgeTerm D x y i j

private theorem colRow (hn : (injLabellings (ZMod p) (G s)).Nonempty) (D : Insertion.Coeff) (x : I→ZMod p) :
    (halfLaw hn).expect (colKernel D x)=arm D x := by
  let μ:=halfLaw hn
  change μ.expect (fun y=>∑ j,∑ S∈supports I, ∏ i∈S,edgeTerm D x y i j)=_
  simp only [ExtractionK.cmp_expect_sum,edgeTerm,prod_mul_distrib,FiniteLaw.expect_const_mul,columnTrace,μ,arm]

theorem average (hn : (injLabellings (ZMod p) (G s)).Nonempty) (D : Insertion.Coeff) (h3 : p%4=3) :
    let μ:=halfLaw hn
    High.form μ (High.star D) (fun _=>1) (fun _=>1)=μ.expect (arm D)+μ.expect (arm (transpose D)) := by
  let μ:=halfLaw hn
  have ed (x y : I→ZMod p) (i j : I) : edgeTerm D x y i j=edgeTerm (transpose D) y x j i := by
    simp only [edgeTerm,transpose,Rat.cast_neg]
    rw [show x i-y j=-(y j-x i) by abel,chiRe_neg (by omega : p≠2) h3,neg_mul_neg]
  have pform (x y : I→ZMod p) : High.star D x y=
      (∑ i,∑ j,edgeTerm D x y i j)+colKernel (transpose D) y x+colKernel D x y := by
    rw [expansion]
    simp only [colKernel]
    congr 1
    congr 1
    exact sum_congr rfl fun i _=>sum_congr rfl fun S _=>prod_congr rfl fun j _=>ed x y i j
  have zero (x : I→ZMod p) (i j : I) : μ.expect (fun y=>edgeTerm D x y i j)=0 := by
    have h:=columnTrace hn {i} j x
    simp only [prod_singleton,starMean_singleton (by omega : p≠2)] at h
    simp only [edgeTerm,FiniteLaw.expect_const_mul,show μ.expect (fun y=>chiRe (y j-x i))=0 from h,mul_zero]
  have e:=Cuts.expect_comm μ μ (fun x y=>colKernel (transpose D) y x)
  simp only [colRow,μ] at e
  dsimp only
  change High.form μ (High.star D) _ _=_
  unfold High.form
  simp only [mul_one,one_mul,pform,FiniteLaw.expect_add,ExtractionK.cmp_expect_sum,zero,sum_const_zero,zero_add]
  rw [e]
  simp only [μ,colRow,add_comm]

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.Arms
