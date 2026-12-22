module

public import Supplement.SelectedUpperRowCycleBound
public import Sarkozy.JointRows.RawStarFrame
public import Sarkozy.SpectralD.WeilStars

/-! The six-site matching-field chart and the unrestricted orthogonal star estimates. -/
@[expose] public section
open scoped BigOperators
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.DoubleE

open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.JointRows.StarOps
  Sarkozy.ExtractionK Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.Labellings Sarkozy.PartV Sarkozy.UpperRecords

def sign (i j : Fin 6) : ℤ := if i.val/2 = j.val/2 then 0 else 1

theorem signs (i j : Fin 6) : sign i j=0 ∨ sign i j=1 ∨ sign i j= -1 := by
  simp [sign]; split <;> simp_all

def neighbours (j : Fin 6) : Finset (Fin 6) := pinNY sign j

theorem degree (j : Fin 6) : (neighbours j).card=4 := by fin_cases j <;> decide +kernel

def supports (j : Fin 6) := (neighbours j).powerset.filter (fun S => 2≤S.card)

theorem support_count (j : Fin 6) : (supports j).card=11 := by fin_cases j <;> decide +kernel

theorem avoids_diagonal (j i : Fin 6) (h : i∈neighbours j) : sign i j=1 := by
  simp [neighbours,pinNY,sign] at h ⊢; aesop

variable {p : ℕ} [Fact p.Prime]

abbrev zeroPins (p : ℕ) (_ : Fin 6) (_ : ZMod p) : ℤ := 0
abbrev tuples (M : Finset (ZMod p)) := pinLab M (zeroPins p)
@[simp] theorem pin_count (i : Fin 6) : pinCount (zeroPins p) i=0 := by simp [pinCount,pinRoots,zeroPins]

noncomputable abbrev coord (p : ℕ) [Fact p.Prime] := fun _ : Fin 6 => FiniteLaw.uniform (ZMod p)
noncomputable abbrev iid (p : ℕ) [Fact p.Prime] := blockLaw (coord p)

noncomputable def density (j : Fin 6) (x : Fin 6 → ZMod p) :=
  (FiniteLaw.uniform (ZMod p)).expect (pinOmega sign x j)

private theorem phi_eq (h3 : p%4=3) (i : Fin 6) (t a : ZMod p) :
    phi (coord p i) t a = PaleyGauss.chiR p (t-a) := by
  unfold phi mchi
  rw [FiniteLaw.expect_uniform,PaleyGauss.sum_chiR_sub h3,zero_div,sub_zero]

private theorem terms (h3 : p%4=3) (j : Fin 6) (x : Fin 6 → ZMod p) :
    density j x-1 = ∑ S∈supports j, wOp (coord p) S (fun _ => 1) x := by
  let ν := FiniteLaw.uniform (ZMod p)
  let v (S : Finset (Fin 6)) := ν.expect (fun t => ∏ i∈S, PaleyGauss.chiR p (t-x i))
  have he : density j x = ∑ S∈(neighbours j).powerset, v S := by
    change ν.expect (pinOmega sign x j) = _
    have h (t : ZMod p) : pinOmega sign x j t =
        ∑ S∈(neighbours j).powerset, ∏ i∈S, PaleyGauss.chiR p (t-x i) := by
      rw [← prod_one_add]
      apply prod_congr rfl
      intro i hi
      simp [avoids_diagonal j i hi,PaleyGauss.chiR]
    rw [show pinOmega sign x j = _ from funext h,expect_finset_sum]
  have h1 (i : Fin 6) : v {i}=0 := by
    simp only [v,prod_singleton,ν,FiniteLaw.expect_uniform]
    have hz : (∑ t, PaleyGauss.chiR p (t-x i))=0 := by
      rw [Fintype.sum_equiv (Equiv.subRight (x i)) (fun t => PaleyGauss.chiR p (t-x i))
        (fun t => PaleyGauss.chiR p t) (fun _ => rfl)]
      unfold PaleyGauss.chiR
      rw [←Int.cast_sum,quadraticChar_sum_zero (PaleyGauss.ringChar_ne_two h3),Int.cast_zero]
    rw [hz,zero_div]
  have piece (S : Finset (Fin 6)) : v S = (if S=∅ then 1 else 0) + (if 2≤S.card then v S else 0) := by
    by_cases h : S=∅
    · subst S; simp [v]
    · by_cases hs : 2≤S.card
      · simp [h,hs]
      · have hp : 0 < S.card := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
        obtain ⟨i,rfl⟩ := card_eq_one.mp (show S.card=1 by omega)
        simp [h1]
  rw [he,sum_congr rfl (fun S _ => piece S),sum_add_distrib,sum_ite_eq',←sum_filter]
  simp only [empty_mem_powerset,↓reduceIte,add_sub_cancel_left,supports]
  apply sum_congr rfl
  intro S _
  simp [v,wOp,phi_eq h3,ν]

theorem density_variance (h3 : p%4=3) (j : Fin 6) :
    (iid p).expect (fun x => (density j x-1)^2) ≤ 11*(p:ℝ)⁻¹ := by
  have h := rawStar_synthesis (by omega : p≠2) (coord p) (κ:=1)
    (fun _ _ => by simp [coord,FiniteLaw.uniform,one_div]) (supports j)
    (fun S hs => card_pos.mp (by have := (mem_filter.mp hs).2; omega))
    (fun _ _ => 1)
  simpa only [terms h3 j,FiveType.ip,mul_one,FiniteLaw.expect_const,sum_const,nsmul_eq_mul,
    support_count,Nat.cast_ofNat,one_mul,←sq,mul_comm,one_pow,mul_one] using h

theorem density_uniform (h3 : p%4=3) (W : WeilBound (ZMod p)) (j : Fin 6) (x : Fin 6 → ZMod p)
    (hx : Function.Injective x) : |density j x-1| ≤ 33*(√(p:ℝ))⁻¹ := by
  rw [terms h3]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _S∈supports j, 3*(√(p:ℝ))⁻¹ := sum_le_sum fun S hS => by
      obtain ⟨hs,hh⟩ := mem_filter.mp hS
      have hc := (card_le_card (mem_powerset.mp hs)).trans_eq (degree j)
      have hn : S.Nonempty := card_pos.mp (by omega)
      have h := abs_starMean_le W hn x hx.injOn
      have heq : wOp (coord p) S (fun _ => 1) x = starMean S x := by
        simp only [wOp,phi_eq h3,one_mul,FiniteLaw.expect_uniform,starMean,SpectralC.starKer,ZMod.card,
          div_eq_mul_inv,←Finset.mul_sum,PaleyGauss.chiR,chiRe]
        ring
      rw [heq]
      apply h.trans
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show (S.card:ℤ)-1 ≤ 3 by omega))
        (by unfold rp; positivity)
    _ = _ := by rw [sum_const,nsmul_eq_mul,support_count]; norm_num; ring

end Sarkozy.RecordInduction.UpperPrime.JointRows.DoubleE
