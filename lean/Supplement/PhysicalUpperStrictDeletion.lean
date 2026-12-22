module

public import Supplement.PhysicalUpperStrictSoft
public import Sarkozy.UpperReference.UpperStars

/-! Deleting only the six queried cross equalities on the physical SS halves.
Each bad equality has conditional probability exactly 1/p in either direction. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Strict

open Finset Sarkozy.Cuts Sarkozy.Recentering
open Sarkozy.Influence (chiR)
variable {p : ℕ} [Fact p.Prime]

private theorem query_size : ∀ φ : Pattern, (querySet φ).card=6 := by decide +kernel

/-- A single coordinate of a uniform injection is uniform in the field. -/
theorem coordinate_probability [Nonempty (Half (ZMod p))] (i : Position) (a : ZMod p) :
    (FiniteLaw.uniform (Half (ZMod p))).expect (fun x => if x i=a then 1 else 0)=1/(p:ℝ) := by
  classical
  let μ := FiniteLaw.uniform (Half (ZMod p))
  let w (b : ZMod p) := μ.expect (fun x => if x i=b then 1 else 0)
  have same (b : ZMod p) : w a=w b := by
    let e := Equiv.embeddingCongr (Equiv.refl Position) (Equiv.swap a b)
    have he (x : Half (ZMod p)) : e x i=b ↔ x i=a := by
      change Equiv.swap a b (x i)=b ↔ _
      simpa only [Equiv.swap_apply_left] using ((Equiv.swap a b).injective.eq_iff (a:=x i) (b:=a))
    dsimp only [w,μ]
    rw [FiniteLaw.expect_uniform,FiniteLaw.expect_uniform,←e.sum_comp (fun x => if x i=b then (1:ℝ) else 0)]
    simp only [he]
  have total : ∑ b,w b=1 := by
    unfold w
    rw [←Sarkozy.JointRows.StarOps.expect_finset_sum]
    simp [FiniteLaw.expect_const]
  simp only [←same,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at total
  change w a=_
  exact (eq_div_iff (by exact_mod_cast (Fact.out : p.Prime).ne_zero)).mpr ((mul_comm _ _).trans total)

noncomputable def removed (φ : Pattern) (x y : Half (ZMod p)) : ℝ := by
  classical exact if ∃ q ∈ querySet φ, y q.2=x q.1 then soft φ x y else 0

private theorem factor_range (a b : ZMod p) : 0 ≤ 1+chiR (b-a) ∧ 1+chiR (b-a) ≤ 2 := by
  by_cases h : b=a
  · simp [h,chiR]
  · rcases quadraticChar_dichotomy (sub_ne_zero.mpr h) with e|e <;> norm_num [chiR,e]

theorem soft_strict (φ : Pattern) (x y : Half (ZMod p)) :
    soft φ x y = 64*(indicator φ x y:ℝ)+removed φ x y := by
  classical
  unfold removed
  split_ifs with coll
  · obtain ⟨q,hq,he⟩ := coll
    have h : ¬ Gate φ x y := fun hg => by simpa [he] using hg q hq
    simp [indicator,h]
  · have e := strict_product φ x y
    have h (q) (hq : q∈querySet φ) : y q.2≠x q.1 := fun he => coll ⟨q,hq,he⟩
    have e' : (∏ q∈querySet φ,(1+quadraticChar (ZMod p) (y q.2-x q.1)))=64*(indicator φ x y:ℤ) := by
      convert e using 1
      apply prod_congr rfl; intro q hq; simp [h q hq]
    unfold soft chiR
    simp only [add_zero]
    exact_mod_cast e'

private theorem bound_point (φ : Pattern) (x y : Half (ZMod p)) :
    0 ≤ removed φ x y ∧ removed φ x y ≤ ∑ q∈querySet φ, (if y q.2=x q.1 then 32 else 0) := by
  classical
  unfold removed
  split_ifs with coll
  · obtain ⟨q,hq,he⟩ := coll
    constructor
    · exact prod_nonneg fun e _ => (factor_range _ _).1
    · have h₁ : soft φ x y ≤ 32 := by
        unfold soft
        rw [←prod_erase_mul _ _ hq,he,sub_self,show chiR (0:ZMod p)=0 by simp [chiR],add_zero,mul_one]
        calc _ ≤ ∏ _ ∈ (querySet φ).erase q, (2:ℝ) := prod_le_prod₀ (fun e _ => (factor_range _ _).1) (fun e _ => (factor_range _ _).2)
             _ = 32 := by rw [prod_const,card_erase_of_mem hq,query_size]; norm_num
      apply h₁.trans
      simpa only [he,ite_true] using (single_le_sum (f:=fun e : Position × Position => if y e.2=x e.1 then (32:ℝ) else 0) (fun _ _ => by positivity) hq)
  · exact ⟨le_rfl,sum_nonneg (fun _ _ => by positivity)⟩

/-- Row and column Schur bounds for the six strict deletions. -/
theorem removed_rows [Nonempty (Half (ZMod p))] (φ : Pattern) (x : Half (ZMod p)) :
    let μ := FiniteLaw.uniform (Half (ZMod p))
    μ.expect (removed φ x) ≤ 192/(p:ℝ) ∧ μ.expect (fun y => removed φ y x) ≤ 192/(p:ℝ) := by
  intro μ
  have unit_price (v a) : μ.expect (fun y => if y v=a then 32 else 0)=32/(p:ℝ) := by
    have h := μ.expect_const_mul 32 (fun y => if y v=a then (1:ℝ) else 0)
    simp only [mul_ite,mul_one,mul_zero] at h
    rw [h,coordinate_probability]; ring
  constructor
  · apply (μ.expect_mono (fun y => (bound_point φ x y).2)).trans_eq
    rw [Sarkozy.JointRows.StarOps.expect_finset_sum]
    simp only [unit_price,sum_const,query_size,nsmul_eq_mul]; push_cast; ring
  · apply (μ.expect_mono (fun y => (bound_point φ y x).2)).trans_eq
    rw [Sarkozy.JointRows.StarOps.expect_finset_sum]
    have col (q : Position × Position) : μ.expect (fun y => if x q.2=y q.1 then (32:ℝ) else 0)=32/p := by
      simpa only [eq_comm] using unit_price q.1 (x q.2)
    simp only [col,sum_const,query_size,nsmul_eq_mul]; push_cast; ring

theorem physical_deletion [Nonempty (Half (ZMod p))] (φ : Pattern) (f g : Half (ZMod p) → ℝ) :
    let μ := FiniteLaw.uniform (Half (ZMod p))
    |kernelForm μ μ (removed φ) f g| ≤ (192/(p:ℝ))*nrm μ f*nrm μ g := by
  intro μ
  have h := UpperReference.UpperStars.schur_kernel μ μ (removed φ) (fun x y => (bound_point φ x y).1)
    (fun x => (removed_rows φ x).1) (fun y => (removed_rows φ y).2) f g
  rw [Real.sqrt_mul_self (by positivity : 0≤192/(p:ℝ))] at h
  rw [kernelForm_apply]
  simpa only [mul_assoc,FiniteLaw.expect_const_mul] using h

end Sarkozy.RecordInduction.UpperRepair.Nine.Strict
