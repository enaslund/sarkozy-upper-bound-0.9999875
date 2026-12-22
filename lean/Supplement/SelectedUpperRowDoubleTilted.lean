module

public import Supplement.SelectedUpperRowDoubleAvoid

/-! The ordinary six-tuple row differs from the unrestricted product of column masses
by at most 2000/p on its support. -/
@[expose] public section
open scoped BigOperators
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.DoubleE

open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows
  Sarkozy.ExtractionK Sarkozy.Peyre Sarkozy.Labellings

variable {p : ℕ} [Fact p.Prime]

private theorem extend_mem (M : Finset (ZMod p)) (x y : Fin 6→ZMod p) :
    y∈tuples (M ∪ univ.image x) ↔ y∈tuples M ∧ ¬∃ i j, x i=y j := by
  simp only [tuple_mem,mem_union,not_or,mem_image,mem_univ,true_and,not_exists]
  constructor
  · rintro ⟨hi,k⟩
    exact ⟨⟨hi,fun j => (k j).1⟩,fun i j => (k j).2 i⟩
  · rintro ⟨⟨hi,k⟩,c⟩
    exact ⟨hi,fun j => ⟨k j,fun i => c i j⟩⟩

private noncomputable def tilted (x : Fin 6→ZMod p) (j : Fin 6) (hj : 0<density j x) :
    FiniteLaw (ZMod p) where
  weight t := (FiniteLaw.uniform (ZMod p)).weight t * pinOmega sign x j t / density j x
  nonneg t := div_nonneg (mul_nonneg ((FiniteLaw.uniform _).nonneg _) (pinOmega_nonneg _ _ _ _)) hj.le
  total := by
    rw [←sum_div,div_eq_one_iff_eq hj.ne']
    rfl

private theorem omega_le (x : Fin 6→ZMod p) (j : Fin 6) (t : ZMod p) : pinOmega sign x j t≤16 := by
  calc
    _ ≤ ∏ _i ∈ neighbours j, (2:ℝ) := prod_le_prod₀
      (fun i _ => (pin_one_add_chi _).1) (fun i _ => (pin_one_add_chi _).2)
    _ = _ := by norm_num [degree]

theorem raw_error (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p))
    (M : Finset (ZMod p)) (hM : M.card≤6) (μ : FiniteLaw (Fin 6→ZMod p))
    (hμ : ∀ x, μ.weight x=if x∈tuples M then ((tuples M).card:ℝ)⁻¹ else 0)
    (x : Fin 6→ZMod p) (hx : μ.weight x≠0) :
    |kone μ (Coll.rawKer sign) x-(∏ j, density j x)| ≤ 2000*(√(p:ℝ))⁻¹^2 := by
  classical
  let I := fun y => y∈tuples M
  let M' := M ∪ univ.image x
  let I' := fun y => y∈tuples M'
  let r := (√(p:ℝ))⁻¹
  let P := prob (iid p) I
  let D := ∏ j, density j x
  have hpos : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hr0 : 0≤r := by dsimp [r]; positivity
  have hr : r≤1/10000000 := RowFoldE.inv_sqrt_le hp
  have hr2 := pow_le_pow_left₀ hr0 hr 2
  have hq : r^2=(p:ℝ)⁻¹ := by dsimp only [r]; rw [inv_pow,Real.sq_sqrt hpos.le]
  have hs : x∈tuples M := by by_contra h; rw [hμ,ite_eq_right h] at hx; exact hx rfl
  have hd (j : Fin 6) := abs_le.mp (density_uniform h3 W j x ((tuple_mem M x).mp hs).1)
  have hdp (j : Fin 6) : 0<density j x := by have := (hd j).1; change -(33*r) ≤ _ at this; linarith
  let ν := fun j => tilted x j (hdp j)
  have hcap (j t) : (ν j).weight t≤17/(p:ℝ) := by
    change (FiniteLaw.uniform (ZMod p)).weight _ * _ / _ ≤ _
    rw [div_le_iff₀ (hdp j)]
    simp only [FiniteLaw.uniform,ZMod.card,←div_eq_inv_mul]
    rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right hpos]
    have h := (hd j).1
    change -(33*r) ≤ _ at h
    linarith [omega_le x j t]
  have hm' : M'.card≤12 := by
    have h := card_union_le M (univ.image x)
    have h' : (univ.image x).card ≤ 6 := card_image_le.trans (by simp)
    dsimp only [M']; omega
  let P' := prob (blockLaw ν) I'
  have hP' : 1-1479*r^2 ≤ P' := by
    apply le_trans _ (weight_bound ν hcap M')
    have hn : (M'.card:ℝ)≤12 := by exact_mod_cast hm'
    rw [hq,div_eq_mul_inv]
    nlinarith only [mul_le_mul_of_nonneg_right hn (inv_nonneg.mpr hpos.le)]
  have hP1 : P≤1 := ((iid p).expect_mono (ind_le_one I)).trans_eq ((iid p).expect_const 1)
  have hP'1 : P'≤1 := ((blockLaw ν).expect_mono (ind_le_one I')).trans_eq ((blockLaw ν).expect_const 1)
  have hP := iid_lower M hM
  change 1-51*r^2≤P at hP
  have hP0 := iid_pos hp M hM
  have hd0 : 0≤D := prod_nonneg fun j _ => (hdp j).le
  have hDu : D≤1001/1000 := by
    calc
      _ ≤ ∏ _j : Fin 6, (1+33*(1/10000000):ℝ) := prod_le_prod₀ (fun j _ => (hdp j).le)
        fun j _ => by have h := (hd j).2; change _≤33*r at h; linarith
      _ ≤ _ := by norm_num
  have wt (y : Fin 6→ZMod p) : (iid p).weight y*(∏ j, pinOmega sign x j (y j)) =
      D*(blockLaw ν).weight y := by
    change (∏ i, (coord p i).weight (y i))*(∏ j, pinOmega sign x j (y j)) =
      (∏ j, density j x)*(∏ j, (ν j).weight (y j))
    rw [←prod_mul_distrib,←prod_mul_distrib]
    apply prod_congr rfl
    intro j _
    change _ = density j x * (_ * _ / density j x)
    field_simp [(hdp j).ne']
  have heq : (iid p).expect (fun y => ind I y * Coll.rawKer sign x y) = D*P' := by
    unfold P' prob FiniteLaw.expect
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    have hI : I' y ↔ I y ∧ ¬∃ i j, x i=y j := extend_mem M x y
    by_cases h : I y <;> by_cases h' : ∃ i j, x i=y j
    all_goals simp only [Peyre.ind,Coll.rawKer,h,h',hI,not_true_eq_false,not_false_eq_true,
      and_self,and_false,false_and,↓reduceIte,one_mul,zero_mul,mul_one,mul_zero]
    exact wt y
  change |μ.expect (Coll.rawKer sign x)-D|≤_
  rw [reference M μ hμ hP0,cond_expect,heq]
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hP0]
    have hw := mul_le_mul_of_nonneg_left hP' hd0
    have hc := mul_le_mul_of_nonneg_right hDu (sq_nonneg r)
    have ha := mul_le_mul_of_nonneg_left hP1 hd0
    nlinarith only [hw,hc,ha,mul_le_mul_of_nonneg_left hP (sq_nonneg r),
      mul_le_mul_of_nonneg_right hr2 (sq_nonneg r),hr0,sq_nonneg r]
  · rw [sub_le_iff_le_add,div_le_iff₀ hP0]
    have hw := mul_le_mul_of_nonneg_left hP'1 hd0
    have hc := mul_le_mul_of_nonneg_right hDu (sq_nonneg r)
    have ha := mul_le_mul_of_nonneg_left hP hd0
    nlinarith only [hw,hc,ha,mul_le_mul_of_nonneg_left hP (sq_nonneg r),
      mul_le_mul_of_nonneg_right hr2 (sq_nonneg r),hr0,sq_nonneg r]

end Sarkozy.RecordInduction.UpperPrime.JointRows.DoubleE
