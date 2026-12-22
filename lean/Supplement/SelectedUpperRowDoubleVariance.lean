module

public import Supplement.SelectedUpperRowDoubleAvoid

/-! A mean-square estimate for the product of the six ordinary column masses. -/
@[expose] public section
open scoped BigOperators
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.DoubleE

open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows
  Sarkozy.ExtractionK Sarkozy.Peyre Sarkozy.Labellings

variable {p : ℕ} [Fact p.Prime]

private theorem deviation {I : Type*} [DecidableEq I] (s : Finset I) (v : I→ℝ)
    {u : ℝ} (hu : 1≤u) (hv : ∀ i, |v i|≤u) :
    |(∏ i∈s, v i)-1| ≤ u^s.card * ∑ i∈s, |v i-1| := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,card_insert_of_notMem hi,pow_succ]
    have h : v i*(∏ j∈s,v j)-1 = v i*((∏ j∈s,v j)-1)+(v i-1) := by ring
    rw [h]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have ha := mul_le_mul (hv i) ih (abs_nonneg _) (by linarith)
    have hb := mul_le_mul_of_nonneg_right
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=s.card) hu) hu) (abs_nonneg (v i-1))
    nlinarith

noncomputable def allDensity (x : Fin 6 → ZMod p) := ∏ j, density j x

theorem product_variance (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p))
    (M : Finset (ZMod p)) (hM : M.card≤6) (μ : FiniteLaw (Fin 6 → ZMod p))
    (hμ : ∀ x, μ.weight x=if x∈tuples M then ((tuples M).card:ℝ)⁻¹ else 0) :
    nrm μ (fun x => allDensity x-1) ≤ 20*(√(p:ℝ))⁻¹ := by
  let r := (√(p:ℝ))⁻¹
  let I := fun y => y∈tuples M
  let P := prob (iid p) I
  let G (j : Fin 6) (x : Fin 6→ZMod p) := density j x-1
  have hr0 : 0≤r := by dsimp [r]; positivity
  have hr : r≤1/10000000 := RowFoldE.inv_sqrt_le hp
  have hr2 := pow_le_pow_left₀ hr0 hr 2
  have hP : 0<P := iid_pos hp M hM
  have hPl : 1-51*r^2≤P := iid_lower M hM
  have hbound (x : Fin 6→ZMod p) : ind I x*(allDensity x-1)^2 ≤
      (1001/1000:ℝ)^2 * (6*∑ j, G j x^2) := by
    by_cases hx : I x
    · rw [ind_of_pos hx,one_mul]
      have hinj := (tuple_mem M x).mp hx
      have hv (j : Fin 6) : |density j x| ≤ 1+33*r := by
        have h := density_uniform h3 W j x hinj.1
        have ht := abs_sub_abs_le_abs_sub (density j x) 1
        simp only [abs_one] at ht
        linarith
      have h := deviation (univ : Finset (Fin 6)) (fun j => density j x) (by linarith : 1≤1+33*r) hv
      simp only [card_univ,Fintype.card_fin] at h
      have hu : (1+33*r)^6 ≤ (1001/1000:ℝ) := by
        apply (pow_le_pow_left₀ (by linarith) (show 1+33*r≤1+33*(1/10000000:ℝ) by linarith) 6).trans
        norm_num
      have hsum : 0≤∑ j, |G j x| := sum_nonneg fun _ _ => abs_nonneg _
      have hh := pow_le_pow_left₀ (abs_nonneg _) (h.trans (mul_le_mul_of_nonneg_right hu hsum)) 2
      rw [sq_abs,mul_pow] at hh
      have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin 6 => (1:ℝ)) (fun j => |G j x|)
      simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_one,sq_abs] at hcs
      exact hh.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg _))
    · rw [ind_of_neg hx,zero_mul]
      positivity
  have havg := (iid p).expect_mono hbound
  simp only [FiniteLaw.expect_const_mul,Peyre.expect_sum] at havg
  have hs : (∑ j : Fin 6, (iid p).expect (fun x => G j x^2)) ≤ 66*r^2 := by
    calc
      _ ≤ ∑ _j : Fin 6, 11*(p:ℝ)⁻¹ := sum_le_sum fun j _ => density_variance h3 j
      _ = _ := by simp [r,inv_pow,Real.sq_sqrt (Nat.cast_nonneg p)]; ring
  rw [reference M μ hμ hP,nrm,ip]
  simp only [←sq,cond_expect]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ hP]
  have hh := mul_le_mul_of_nonneg_left hPl (sq_nonneg (20*r))
  have hh' := mul_le_mul_of_nonneg_right hr2 (sq_nonneg r)
  change _ ≤ (20*r)^2*P
  nlinarith only [havg,hs,hh,hh',sq_nonneg r]

end Sarkozy.RecordInduction.UpperPrime.JointRows.DoubleE
