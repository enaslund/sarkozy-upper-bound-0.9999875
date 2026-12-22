module

public import Supplement.SelectedOrdinaryPrincipalWeights
public import Supplement.SelectedOrdinaryPrincipalOperators
public import Sarkozy.SecondOrder.WeightedStars

/-! The uniform Gram matrix of distinct old-pin monomials has off-diagonal
price at most nine inverse square roots. Common roots are explicitly removed. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Principal
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.ExtractionK Sarkozy.JointRows
  Sarkozy.JointRows.StarOps Sarkozy.JointRows.PaleyGauss Sarkozy.SecondOrder Sarkozy.Labellings
variable {p : ℕ} [Fact p.Prime]

noncomputable def mon (b : Flat p) (U : Finset I) (z : ZMod p) : ℝ := ∏i∈U,chiR p (z-b i)
noncomputable def ideal (b : Flat p) (T : Finset I) (z : ZMod p) : ℝ := ∑U∈activePins T,(weight T U:ℝ)*mon b U z

theorem abs_mon (b : Flat p) (U : Finset I) (z : ZMod p) : |mon b U z|≤1 :=
  abs_prod_le_one U _ (fun _=>abs_chiR_le_one _)

theorem inner_monomials (hW : Target.Weil) (hp : 10^14≤p) {b : Flat p} (hb : Function.Injective b)
    {U V : Finset I} (hU : U.card≤4) (hV : V.card≤4) (ne : U≠V) :
    |ip (FiniteLaw.uniform (ZMod p)) (mon b U) (mon b V)|≤9*(√(p:ℝ))⁻¹ := by
  classical
  let Z := (U\V)∪(V\U)
  let B := (U∩V).image b
  let r := (√(p:ℝ))⁻¹
  have nz : Z.Nonempty := by
    apply nonempty_iff_ne_empty.mpr;intro e
    apply ne;ext x
    have n : x∉Z := by simp [e]
    simp only [Z,mem_union,mem_sdiff] at n;tauto
  have sz : Z.card≤8 := (card_union_le ..).trans ((Nat.add_le_add (card_le_card sdiff_subset) (card_le_card sdiff_subset)).trans (Nat.add_le_add hU hV))
  have bn : B.card≤4 := card_image_le.trans ((card_le_card inter_subset_left).trans hU)
  let E (z : ZMod p) := mon b U z*mon b V z-mon b Z z
  have point (z) : |E z|≤ if z∈B then 1 else 0 := by
    split_ifs with inB
    · obtain ⟨i,m,eq⟩:=mem_image.mp inB
      have zU : mon b U z=0 := prod_eq_zero (mem_inter.mp m).1 (by simp [←eq,chiR])
      rw [show E z= -mon b Z z by dsimp only [E];rw [zU];ring,abs_neg]
      exact abs_mon .. 
    · let a (i : I) := chiR p (z-b i)
      have v : (∏i∈U∩V,a i)*(∏i∈U∩V,a i)=1 := by
        rw [←prod_mul_distrib]
        exact prod_eq_one fun i hi=>chiR_sq (sub_ne_zero.mpr (fun eq=>inB (mem_image.mpr ⟨i,hi,eq.symm⟩)))
      have facU : (∏i∈U\V,a i)*(∏i∈U∩V,a i)=∏i∈U,a i := by
        rw [←prod_union (by exact disjoint_left.mpr (fun _ x y=>(mem_sdiff.mp x).2 (mem_inter.mp y).2)),sdiff_union_inter]
      have facV : (∏i∈V\U,a i)*(∏i∈U∩V,a i)=∏i∈V,a i := by
        rw [inter_comm U V,←prod_union (by exact disjoint_left.mpr (fun _ x y=>(mem_sdiff.mp x).2 (mem_inter.mp y).2)),sdiff_union_inter]
      have dj : Disjoint (U\V) (V\U) := disjoint_left.mpr fun _ x y=>(mem_sdiff.mp x).2 (mem_sdiff.mp y).1
      change |(∏i∈U,a i)*(∏i∈V,a i)-∏i∈(U\V)∪(V\U),a i|≤0
      rw [←facU,←facV,prod_union dj,show (∏i∈U\V,a i)*(∏i∈U∩V,a i)*((∏i∈V\U,a i)*(∏i∈U∩V,a i))=
        (∏i∈U\V,a i)*(∏i∈V\U,a i)*((∏i∈U∩V,a i)*(∏i∈U∩V,a i)) by ring,v,mul_one,sub_self,abs_zero]
  have pp : (0:ℝ)<p := Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  let uni := FiniteLaw.uniform (ZMod p)
  have rem : |uni.expect E|≤4/(p:ℝ) := by
    rw [FiniteLaw.expect_uniform,ZMod.card,abs_div,abs_of_pos pp]
    apply div_le_div_of_nonneg_right _ pp.le
    apply ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun z _=>point z)).trans
    simp only [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast bn
  have ht := abs_starW_le hW (by omega : p≠2) hb nz
  have raw : |uni.expect (mon b Z)|≤7*r := by
    have deg : (Z.card:ℝ)-1≤7 := by exact_mod_cast (show (Z.card:ℤ)-1≤7 by omega)
    apply le_trans _ (mul_le_mul_of_nonneg_right deg (show 0≤r by positivity))
    simpa only [uni,r,FiniteLaw.expect_uniform,ZMod.card,starW,mon,chiR,one_div,div_eq_inv_mul,mul_one,one_mul,mul_comm] using ht
  have eq : ip uni (mon b U) (mon b V)=uni.expect E+uni.expect (mon b Z) := by
    unfold ip;rw [←FiniteLaw.expect_add];exact uni.expect_congr fun z=>by dsimp only [E];ring
  rw [eq]
  apply ((abs_add_le ..).trans (add_le_add rem raw)).trans
  have r2 : (p:ℝ)⁻¹=r^2 := by dsimp only [r];rw [inv_pow,Real.sq_sqrt pp.le]
  rw [div_eq_mul_inv,r2]
  nlinarith only [mul_le_mul_of_nonneg_right (Base.rate hp) (show 0≤r by positivity),show 0≤r by positivity]

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Principal
