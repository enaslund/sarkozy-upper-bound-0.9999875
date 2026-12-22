module

public import Supplement.SelectedOrdinaryColumnFixed
public import Supplement.SelectedOrdinaryMarginalRatios
public import Sarkozy.JointRows.PinnedCoordinateMeans

/-! Replacing a hard column by its genuine four-pin center expectation costs only excluded labels. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Column
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.JointRows.StarOps
   Sarkozy.JointRows.PaleyGauss Sarkozy.Labellings Sarkozy.ExtractionK Marginal
variable {p : ℕ} [Fact p.Prime]

noncomputable def exterior (s : Sign) (x : Flat p) (j : I) (z : ZMod p) : ℝ :=
  ∏i,(1+(s i j:ℝ)*chiR p (z-x i))

noncomputable def outer (ν : I→FiniteLaw (ZMod p)) (s : Sign) (x : Flat p) (j : I) : ℝ :=
  (ν j).expect (exterior s x j)

theorem product_factor (h3 : p%4=3) (b x : Flat p) (d : Bool×I) (z : ZMod p) :
    columnProduct b x d.1 d.2 z=value b d z * exterior (matrix d.1) x d.2 z := by
  have char (i : I) : chiR p ((matrix d.1 i d.2:ℤ):ZMod p)=(matrix d.1 i d.2:ℝ) := by
    rcases signs d.1 i d.2 with h|h|h <;> rw [h] <;> norm_num [chiR,chi_neg_one h3]
  have red : exterior (matrix d.1) x d.2 z = ∏i∈pinNY (matrix d.1) d.2,(1+(matrix d.1 i d.2:ℝ)*chiR p (z-x i)) := by
    symm
    apply prod_subset (subset_univ _)
    intro i _ n
    have q : matrix d.1 i d.2=0 := by by_contra m;exact n (mem_filter.mpr ⟨mem_univ _,m⟩)
    simp only [q,Int.cast_zero,zero_mul,add_zero]
  rw [red]
  unfold columnProduct value N oldN
  rw [prod_disjSum,prod_disjSum,prod_empty,mul_one]
  apply congrArg (_*·)
  apply prod_congr rfl
  intro i _
  change 1+chiR p ((matrix d.1 i d.2:ZMod p)*(z-x i))=_
  rw [chiR_mul,char]

private theorem scale_avg {P A X Y : ℝ} (hp : P≠0) (ha : A≠0) :
    P/(16*A)*(1/P*(16*X+Y))-X/A=P/(16*A)*Y/P := by field_simp;ring

theorem outer_close (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p))
    {b x : Flat p} (hb : Function.Injective b) (good : x∈S b) (d : Bool×I) :
    |ratio b x (matrix d.1) d.2-outer (Base.sites hp W hb) (matrix d.1) x d.2|≤40000/(p:ℝ) := by
  let A0 := A b d.2
  let B := M b
  let U := columnProduct b x d.1 d.2
  let f := exterior (matrix d.1) x d.2
  let n := normalizer b d.2
  have a0 : (0:ℝ)<A0.card := Nat.cast_pos.mpr (Base.positive hp W hb d.2).card_pos
  have pp : (0:ℝ)<p := Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have e (z : ZMod p) : U z=(if z∈A0 then 16*f z else 0)+(if z∈B then U z else 0) := by
    by_cases old : z∈B
    · have na : z∉A0 := fun m=>(mem_filter.mp m).2.1 old
      simp only [na,old,ite_false,ite_true,zero_add]
    · rw [ite_eq_right old,add_zero]
      change columnProduct b x d.1 d.2 z=_
      rw [product_factor h3,value_outside hb d z old]
      change (if z∈A0 then (16:ℝ) else 0)*f z=_
      split <;> simp_all only [zero_mul]
  have z0 : 0≤∑z∈B,U z := sum_nonneg fun z _=>(product_bounds b x d.1 d.2 z).1
  have z1 : (∑z∈B,U z)≤12288 := by
    calc _ ≤ ∑_z∈B,(1024:ℝ) := sum_le_sum fun z _=>(product_bounds b x d.1 d.2 z).2
         _ ≤ _ := by simp only [sum_const,nsmul_eq_mul];have a : (B.card:ℝ)≤12 := by exact_mod_cast cap b
                     linarith only [a]
  have tot : ∑z,U z=16*(∑z∈A0,f z)+∑z∈B,U z := by
    rw [sum_congr rfl (fun z _=>e z),sum_add_distrib,←sum_filter,filter_mem_eq_inter,univ_inter,
      ←sum_filter,filter_mem_eq_inter,univ_inter,mul_sum]
  have change : outer (Base.sites hp W hb) (matrix d.1) x d.2=(∑z∈A0,f z)/A0.card := by
    exact Sarkozy.JointRows.PinCoordinate.expect_unifOn A0 (Base.positive hp W hb d.2) f
  have eq : n*soft b x d.1 d.2-outer (Base.sites hp W hb) (matrix d.1) x d.2=n*(∑z∈B,U z)/p := by
    rw [change];change n*((1/(p:ℝ))*∑z,U z)-_=_
    rw [tot]
    exact scale_avg pp.ne' a0.ne'
  have n0 : 0≤n := div_nonneg pp.le (mul_nonneg (by norm_num) a0.le)
  have nn : |n|≤1001/1000 := by
    rw [abs_of_nonneg n0]
    have a := (abs_le.mp (normalizer_dev hp W hb d.2)).2
    change n-1≤30*(√(p:ℝ))⁻¹ at a
    linarith only [a,Base.rate hp]
  have s := soft_count hb good d.1 d.2
  change |soft b x d.1 d.2-hardColumn b x d.1 d.2|≤24576/p at s
  have D := abs_sub_le (ratio b x (matrix d.1) d.2) (n*soft b x d.1 d.2) (outer (Base.sites hp W hb) (matrix d.1) x d.2)
  apply D.trans
  rw [eq,ratio_eq]
  change |n*hardColumn b x d.1 d.2-n*soft b x d.1 d.2|+|n*(∑z∈B,U z)/p|≤_
  rw [←mul_sub,abs_mul,abs_sub_comm,abs_div,abs_mul,abs_of_nonneg z0,abs_of_pos pp]
  have a := mul_le_mul nn s (abs_nonneg _) (by norm_num)
  have t := div_le_div_of_nonneg_right (mul_le_mul nn z1 z0 (by norm_num)) pp.le
  rw [div_eq_mul_inv (24576:ℝ) (p:ℝ)] at a
  rw [div_eq_mul_inv (1001/1000*12288:ℝ) (p:ℝ)] at t
  rw [div_eq_mul_inv (40000:ℝ) (p:ℝ)]
  linarith only [a,t,inv_nonneg.mpr pp.le]

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Column
