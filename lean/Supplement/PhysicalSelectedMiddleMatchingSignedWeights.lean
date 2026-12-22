module

public import Supplement.PhysicalSelectedMiddleMatchingChamberArrows

/-! Complementary-weight estimates for the genuinely signed crossed
two-block kernel, prior to the common chamber average. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.MatchingStar
open Finset Sarkozy.PartV Sarkozy.BlockSpecPaper Sarkozy.CancellationSteps Sarkozy.MainAnchor Sarkozy.FirstStagePaper MatchingPair
open scoped BigOperators

set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

private theorem weight_amgm {a b x y : ℝ} (ha : 0≤a) (hb : 0≤b) (hp : 1≤a*b)
    (hx : 0≤x) (hy : 0≤y) : Real.sqrt x*Real.sqrt y ≤ (a*x+b*y)/2 := by
  have h : 1 ≤ Real.sqrt a*Real.sqrt b := by rw [←Real.sqrt_mul ha];exact Real.one_le_sqrt.mpr hp
  have h1:=mul_le_mul_of_nonneg_right h (mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y))
  rw [one_mul] at h1
  apply (le_div_iff₀ (by norm_num)).mpr
  calc _ ≤ 2*(Real.sqrt a*Real.sqrt x)*(Real.sqrt b*Real.sqrt y) :=
         (mul_le_mul_of_nonneg_right h1 (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)
       _ ≤ (Real.sqrt a*Real.sqrt x)^2+(Real.sqrt b*Real.sqrt y)^2 := by
         nlinarith only [sq_nonneg (Real.sqrt a*Real.sqrt x-Real.sqrt b*Real.sqrt y)]
       _ = _ := by rw [mul_pow,mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hb,Real.sq_sqrt hx,Real.sq_sqrt hy]

private theorem complementary_total (v : Fin 2→Fin 2→ℝ) :
    (∑i,∑j,(v i j+v (1-i) (1-j))/2) =∑i,∑j,v i j := by
  simp only [Fin.sum_univ_two]
  change ((v 0 0+v 1 1)/2+(v 0 1+v 1 0)/2)+((v 1 0+v 0 1)/2+(v 1 1+v 0 0)/2)=_
  ring

private theorem act_inverse : ∀ (s : Bool) (k : Fin 6) (i : Fin 3),
    act s k (act s (reverseChamber k) i)=i ∧ act s (reverseChamber k) (act s k i)=i := by decide +kernel

private def chartPerm (s : Bool) (k : Fin 6) : Fin 3 ≃ Fin 3 where
  toFun := act s k
  invFun := act s (reverseChamber k)
  left_inv i := (act_inverse s k i).2
  right_inv i := (act_inverse s k i).1

private theorem extend_mask (s t : Bool) (E : Fin 3→Fin 3→ℝ) :
    (∑i : Fin 2,∑j : Fin 2,(weight s t i.castSucc j.castSucc:ℝ)*E i.castSucc j.castSucc)=
      ∑i : Fin 3,∑j : Fin 3,(weight s t i j:ℝ)*E i j := by
  have hz : ∀s t (a : Fin 3),weight s t 2 a=0 ∧ weight s t a 2=0 := by decide +kernel
  have hr a := (hz s t a).1
  have hc a := (hz s t a).2
  simp only [Fin.sum_univ_two,Fin.sum_univ_three,hr,hc,Rat.cast_zero,zero_mul,add_zero]
  rfl

private theorem mask_sum (s t : Bool) (k : Fin 6) (E : Fin 3→Fin 3→ℝ) :
    (∑i : Fin 2,∑j : Fin 2,(weight s t i.castSucc j.castSucc:ℝ)*E (mark s k i) (mark t k j))=
      ∑i,∑j,(weight s t (act s k i) (act t k j):ℝ)*E i j := by
  unfold mark
  rw [extend_mask s t (fun i j=>E (act s (reverseChamber k) i) (act t (reverseChamber k) j))]
  apply Fintype.sum_equiv (chartPerm s k).symm
  intro i
  apply Fintype.sum_equiv (chartPerm t k).symm
  intro j
  change _=(weight s t (act s k (act s (reverseChamber k) i)) (act t k (act t (reverseChamber k) j)):ℝ)*_
  rw [(act_inverse s k i).1,(act_inverse t k j).1]
  rfl

noncomputable def coordinateEnergy (w : Target.Weil) {b c : Blk} (s t : Bool)
    (F : Half b→Half c→ℝ) (i j : Fin 3) := labelsE b c (fun u v=>adjoint w s t i j F u v^2)

theorem raw_weight (w : Target.Weil) {b c : Blk} (s t : Bool) (k : Fin 6) (F : Half b→Half c→ℝ) :
    |rawChamber w s t k F| ≤ ∑i,∑j,(weight s t (act s k i) (act t k j):ℝ)*coordinateEnergy w s t F i j := by
  let e (i j : Fin 2) := coordinateEnergy w s t F (mark s k i) (mark t k j)
  let v (i j : Fin 2) := (weight s t i.castSucc j.castSucc:ℝ)*e i j
  have he i j : 0≤e i j := by
    unfold e coordinateEnergy labelsE
    apply base_positive
    intro u
    apply base_positive
    exact fun _=>sq_nonneg _
  have h i j : |arrow w s t (mark s k i) (mark t k j) (mark s k (1-i)) (mark t k (1-j)) F| ≤
      (v i j+v (1-i) (1-j))/2 := by
    rw [arrow_signed]
    apply (twoOp_bound b c _ _).trans
    apply weight_amgm (Rat.cast_nonneg.mpr (exact_pair.1 ..)) (Rat.cast_nonneg.mpr (exact_pair.1 ..)) _ (he i j) (he (1-i) (1-j))
    exact_mod_cast exact_pair.2.1 s t i j
  rw [chamber_arrows,←mask_sum]
  calc _ ≤ ∑i,∑j,|arrow w s t (mark s k i) (mark t k j) (mark s k (1-i)) (mark t k (1-j)) F| :=
         (abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ _=>abs_sum_le_sum_abs ..)
       _ ≤ ∑i,∑j,(v i j+v (1-i) (1-j))/2 := sum_le_sum fun i _=>sum_le_sum fun j _=>h i j
       _ = _ := complementary_total v

end Sarkozy.RecordInduction.Selected.Repair.MatchingStar
