module

public import Supplement.SelectedOrdinaryColumnOuter
public import Supplement.SelectedOrdinaryPrincipalData
public import Sarkozy.JointRows.StarExpansion

/-! Exact-support expansion of both ordinary-layer hard-center expectations. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Column
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.JointRows.StarOps
  Sarkozy.JointRows.PaleyGauss Sarkozy.Labellings
variable {p : ℕ} [Fact p.Prime]

abbrev Sites (p : ℕ) [Fact p.Prime] := I→FiniteLaw (ZMod p)
def signProduct (s : Sign) (T : Finset I) (j : I) : ℤ := ∏i∈T,s i j
noncomputable def complement (ν : Sites p) (s : Sign) (T : Finset I) (j : I) (t : ZMod p) : ℝ :=
  ∏i∈univ \ T,(1+(s i j:ℝ)*mchi (ν i) t)
noncomputable def oneTerm (ν : Sites p) (d : Bool) (T : Finset I) (j : I) (t : ZMod p) : ℝ :=
  (signProduct (matrix d) T j:ℝ)*((p:ℝ)*(ν j).weight t)*(complement ν (matrix d) T j t-1)
noncomputable def fullAmp (ν : Sites p) (T : Finset I) (t : ZMod p) : ℝ :=
  ∑j, ((p:ℝ)*(ν j).weight t)*((signProduct (matrix true) T j:ℝ)*complement ν (matrix true) T j t-
     (signProduct (matrix false) T j:ℝ)*complement ν (matrix false) T j t)
noncomputable def outerDiff (ν : Sites p) (x : Flat p) : ℝ :=
  ∑j,(outer ν (matrix true) x j-outer ν (matrix false) x j)
abbrev nonempty : Finset (Finset I) := univ.erase ∅
noncomputable def correction (ν : Sites p) (d : Bool) (x : Flat p) : ℝ :=
  ∑j,∑T∈nonempty,wOp ν T (oneTerm ν d T j) x
noncomputable def emptyPart (ν : Sites p) : ℝ := (FiniteLaw.uniform (ZMod p)).expect (fullAmp ν ∅)

theorem change_measure (μ : FiniteLaw (ZMod p)) (f : ZMod p→ℝ) :
    (FiniteLaw.uniform (ZMod p)).expect (fun t=>((p:ℝ)*μ.weight t)*f t) = μ.expect f := by
  rw [FiniteLaw.expect_uniform,ZMod.card]
  unfold FiniteLaw.expect
  rw [div_eq_iff (by exact_mod_cast (Fact.out : p.Prime).ne_zero),Finset.sum_mul]
  apply sum_congr rfl;intro t _;ring

private theorem expand (ν : Sites p) (s : Sign) (x : Flat p) (j : I) (t : ZMod p) :
    (∏ i, (1+(s i j:ℝ)*chiR p (t-x i))) = ∑ T : Finset I,
      (signProduct s T j:ℝ)*complement ν s T j t*∏ i∈T,phi (ν i) t (x i) := by
  have split (i : I) : 1+(s i j:ℝ)*chiR p (t-x i) =
      ((s i j:ℝ)*phi (ν i) t (x i))+(1+(s i j:ℝ)*mchi (ν i) t) := by unfold phi;ring
  simp_rw [split]
  rw [Finset.prod_add]
  simp only [powerset_univ]
  apply sum_congr rfl;intro T _
  rw [prod_mul_distrib,signProduct,Int.cast_prod]
  unfold complement;ring

theorem expansion (ν : Sites p) (x : Flat p) :
    outerDiff ν x=∑T : Finset I,wOp ν T (fullAmp ν T) x := by
  have formula (s : Sign) (j : I) : outer ν s x j=(FiniteLaw.uniform (ZMod p)).expect
      (fun t=>((p:ℝ)*(ν j).weight t)*∏ i,(1+(s i j:ℝ)*chiR p (t-x i))) := (change_measure _ _).symm
  unfold outerDiff
  simp_rw [formula]
  simp only [wOp,fullAmp,FiniteLaw.expect_uniform,ZMod.card,sum_mul]
  simp_rw [expand ν]
  simp only [←sub_div,←sum_sub_distrib,mul_sum,←sum_div]
  rw [sum_comm]
  apply congrArg (· / (p:ℝ))
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl;intro t _
  rw [sum_comm]
  apply sum_congr rfl;intro T _
  apply sum_congr rfl;intro j _;ring

theorem one_split (ν : Sites p) (T : Finset I) (x : Flat p) :
    wOp ν T (fullAmp ν T) x=wOp ν T (Principal.amplitude ν T) x+
       ((∑j,wOp ν T (oneTerm ν true T j) x)-(∑j,wOp ν T (oneTerm ν false T j) x)) := by
  unfold wOp
  simp only [←StarOps.expect_finset_sum,←FiniteLaw.expect_sub,←FiniteLaw.expect_add]
  apply FiniteLaw.expect_congr;intro t
  simp only [Principal.amplitude,fullAmp,oneTerm,sum_mul,←sum_sub_distrib,←sum_add_distrib,Principal.alpha_cast,
     signProduct,Int.cast_prod]
  apply sum_congr rfl;intro j _;ring

theorem outer_split (ν : Sites p) (x : Flat p) :
    outerDiff ν x=emptyPart ν+Principal.principal ν x+(correction ν true x-correction ν false x) := by
  rw [expansion,←sum_erase_add _ _ (mem_univ (∅:Finset I))]
  have z : wOp ν ∅ (fullAmp ν ∅) x=emptyPart ν := by simp only [wOp,emptyPart,prod_empty,mul_one]
  simp_rw [z,one_split ν]
  rw [sum_add_distrib,sum_sub_distrib]
  unfold correction Principal.principal
  change _+((∑T∈nonempty,∑j,_) - (∑T∈nonempty,∑j,_))+_=_
  conv_lhs => enter [1,2,1];rw [sum_comm]
  conv_lhs => enter [1,2,2];rw [sum_comm]
  ring

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Column
