module

public import Supplement.PhysicalSelectedFiniteUpperHigherSupports
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Even and odd arm subsets, excluding the empty and singleton markings
in the higher family. The singleton term is subtracted at its actual mass. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
open Finset Sarkozy.RecordExpansion
open Classical
variable {J : Type} [DecidableEq J]

noncomputable def paritySets (s : Finset J) (odd : Bool) :=
  s.powerset.filter (fun T => if odd then Odd T.card else Even T.card)

noncomputable def armSubsetPrice (s : Finset J) (odd : Bool) (p : J → ℝ) :=
  ∑T∈paritySets s odd,∏a∈T,p a

noncomputable def higherSubsetPrice (s : Finset J) (odd : Bool) (p : J → ℝ) :=
  ∑T∈(paritySets s odd).filter (fun T => 2≤T.card),∏a∈T,p a

omit [DecidableEq J] in
private theorem parity_id (s : Finset J) (odd : Bool) (p : J → ℝ) :
    armSubsetPrice s odd p =
      ((∏a∈s,(1+p a)) + (if odd then -1 else 1)*(∏a∈s,(1-p a)))/2 := by
  have neg : (∏ a∈s,(1-p a)) = ∑ T∈s.powerset,(-1:ℝ)^T.card*∏a∈T,p a := by
    simpa only [sub_eq_add_neg,prod_neg] using Finset.prod_one_add (f:=fun a => -p a) s
  rw [Finset.prod_one_add,neg,mul_sum,←sum_add_distrib,sum_div]
  unfold armSubsetPrice paritySets
  rw [sum_filter]
  apply sum_congr rfl
  intro T _
  by_cases h : Even T.card
  · have n := Nat.not_odd_iff_even.mpr h
    cases odd <;> simp [h,n,h.neg_one_pow]
  · have n := Nat.not_even_iff_odd.mp h
    cases odd <;> simp [h,n,n.neg_one_pow]

private theorem head_removed (s : Finset J) (p : J → ℝ) :
    higherSubsetPrice s false p=armSubsetPrice s false p-1 ∧
    higherSubsetPrice s true p=armSubsetPrice s true p-∑a∈s,p a := by
  have even : (paritySets s false).filter (fun T => 2≤T.card) = (paritySets s false).erase ∅ := by
    ext T
    simp only [paritySets,Bool.false_eq_true,ite_false,mem_filter,mem_powerset,mem_erase]
    constructor
    · rintro ⟨⟨sub,h⟩,n⟩
      exact ⟨fun q => by subst T;simp at n,sub,h⟩
    · rintro ⟨h,sub,n⟩
      obtain ⟨k,hk⟩ := n
      have pos : 0<T.card := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
      exact ⟨⟨sub,⟨k,hk⟩⟩,by omega⟩
  have odd : (paritySets s true).filter (fun T => 2≤T.card) = paritySets s true \ s.powersetCard 1 := by
    ext T
    simp only [paritySets,ite_true,mem_filter,mem_powerset,mem_sdiff,mem_powersetCard]
    constructor
    · rintro ⟨h,n⟩
      exact ⟨h,fun h' => by omega⟩
    · rintro ⟨⟨sub,⟨k,hk⟩⟩,n⟩
      have hn : T.card ≠ 1 := fun z => n ⟨sub,z⟩
      exact ⟨⟨sub,⟨k,hk⟩⟩,by omega⟩
  have e : ∅∈paritySets s false := by simp [paritySets]
  have o : s.powersetCard 1 ⊆ paritySets s true := by
    intro T h
    obtain ⟨sub,n⟩ := mem_powersetCard.mp h
    exact mem_filter.mpr ⟨mem_powerset.mpr sub,by simp [n]⟩
  unfold higherSubsetPrice armSubsetPrice
  rw [even,odd,sum_sdiff_eq_sub o,powersetCard_one,sum_map]
  have empty := add_sum_erase (paritySets s false) (fun T => ∏a∈T,p a) e
  simp only [prod_empty] at empty
  constructor
  · linarith only [empty]
  · simp

theorem subset_parity_caps (s : Finset J) (p : J → ℝ) (hp : ∀a,0≤p a) {x : ℝ} (h : (∑a∈s,p a) ≤ x) :
    armSubsetPrice s false p ≤ Real.cosh x ∧ armSubsetPrice s true p ≤ Real.sinh x ∧
    higherSubsetPrice s false p ≤ Real.cosh x-1 ∧ higherSubsetPrice s true p ≤ Real.sinh x-x := by
  have ss : 0≤∑a∈s,p a := sum_nonneg fun a _ => hp a
  obtain ⟨_,_,ec,oc⟩ := prod_bounds (fun _ : J => (0:ℝ)) p (fun _ => le_rfl) hp s
  simp only [add_zero,sum_const_zero,Real.exp_zero,one_mul] at ec oc
  have e : armSubsetPrice s false p ≤ Real.cosh (∑a∈s,p a) := by
    rw [parity_id];simp only [Bool.false_eq_true,ite_false,one_mul];linarith only [ec]
  have o : armSubsetPrice s true p ≤ Real.sinh (∑a∈s,p a) := by
    rw [parity_id];simp only [ite_true,neg_one_mul];linarith only [oc]
  have ce : armSubsetPrice s false p ≤ Real.cosh x := e.trans (Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg ss,abs_of_nonneg (ss.trans h)];exact h))
  obtain ⟨pe,po⟩ := head_removed s p
  refine ⟨ce,o.trans (Real.sinh_le_sinh.mpr h),pe.trans_le (sub_le_sub_right ce 1),?_⟩
  rw [po]
  exact (sub_le_sub_right o _).trans (Real.sinh_sub_id_strictMono.monotone h)

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
