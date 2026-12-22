module

public import Supplement.SelectedOrdinaryPrincipalWeights

/-! A nonzero signed center coefficient is supported on a physical column
neighbourhood. Singleton and pair supports have absolute center coefficient mass at most six. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Principal
open Finset Sarkozy.JointRows Sarkozy.ExtractionK
set_option maxRecDepth 40000

def smalls := supports.filter fun T=>T.card≤2

theorem col_cards : ∀d j,(cols d j).card=if d then 6 else 4 := by decide +kernel
theorem small_counts : ∀d j,((cols d j).powerset.filter fun T=>T.card≤2).card≤ if d then 22 else 11 := by decide +kernel

theorem abs_pow_factor {T : Finset I} (A : I→ℤ) (unit : ∀i,|A i|≤1) :
    |∏i∈T,A i|≤1 := by
  rw [abs_prod]
  exact (prod_le_prod₀ (fun _ _=>abs_nonneg _) (fun i (_:i∈T)=>unit i)).trans_eq prod_const_one

theorem cross_charge (d : Bool) (j : I) (T : Finset I) :
    |∏i∈T,matrix d i j| ≤ if T⊆cols d j then 1 else 0 := by
  split_ifs with sub
  · exact abs_pow_factor _ fun i=>by rcases signs d i j with h|h|h <;> rw [h] <;> norm_num
  · obtain ⟨i,hi,no⟩:=not_subset.mp sub
    have z : matrix d i j=0 := by simpa [cols,pinNY] using no
    rw [prod_eq_zero hi z,abs_zero]

theorem alpha_bound (T : Finset I) (j : I) :
    |alpha T j|≤ (if T⊆cols true j then (1:ℤ) else 0)+(if T⊆cols false j then 1 else 0) :=
  (abs_sub ..).trans (add_le_add (cross_charge ..) (cross_charge ..))

theorem pair_abs : ∀i j : I,absMass {i,j}≤6 := by decide +kernel

theorem small_max {T : Finset I} (h : T∈smalls) : absMass T≤6 := by
  have le2 := (mem_filter.mp h).2
  have n : 0<T.card := card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp (mem_filter.mp h).1).1)
  rcases (show T.card=1 ∨ T.card=2 by omega) with one|two
  · obtain ⟨i,rfl⟩:=card_eq_one.mp one
    simpa using pair_abs i i
  · obtain ⟨i,j,_,rfl⟩:=card_eq_two.mp two
    exact pair_abs i j

theorem absMass_le (T : Finset I) : absMass T≤24 := by
  have h (j : I) : |alpha T j|≤2 := by
    apply (alpha_bound T j).trans
    split_ifs <;> decide
  exact (sum_le_sum (s:=univ) (fun j _=>h j)).trans_eq (by norm_num)

theorem mass_total (D : Finset (Finset I)) {a b : ℕ}
    (tc : ∀j,(D.filter fun T=>T⊆cols true j).card≤a)
    (fc : ∀j,(D.filter fun T=>T⊆cols false j).card≤b) :
    ∑T∈D,absMass T≤12*(a+b:ℕ) := by
  unfold absMass
  rw [sum_comm]
  calc
    _≤∑_j:I,((a:ℤ)+b) := by
      apply sum_le_sum;intro j _
      apply (sum_le_sum (s:=D) (fun T _=>alpha_bound T j)).trans
      simp only [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast add_le_add (tc j) (fc j)
    _=_ := by norm_num

theorem total_abs : ∑T∈supports,absMass T≤960 := by
  have count (d : Bool) (j : I) : (supports.filter fun T=>T⊆cols d j).card≤ if d then 64 else 16 := by
    have h := card_le_card (show (supports.filter fun T=>T⊆cols d j)⊆(cols d j).powerset by
      intro T m;exact mem_powerset.mpr (mem_filter.mp m).2)
    rw [card_powerset,col_cards] at h;cases d <;> exact h
  exact mass_total supports (a:=64) (b:=16) (count true) (count false)

theorem small_abs : ∑T∈smalls,absMass T≤396 := by
  have count (d : Bool) (j : I) : (smalls.filter fun T=>T⊆cols d j).card≤ if d then 22 else 11 := by
    apply (card_le_card _).trans (small_counts d j)
    intro T m
    obtain ⟨l,h⟩:=mem_filter.mp m
    exact mem_filter.mpr ⟨mem_powerset.mpr h,(mem_filter.mp l).2⟩
  exact mass_total smalls (a:=22) (b:=11) (count true) (count false)

theorem square_abs (D : Finset (Finset I)) (m : ℤ) (a : ∀ T ∈ D, absMass T ≤ m) :
    ∑T∈D,absMass T^2 ≤ m * (∑T∈D,absMass T) := by
  rw [mul_sum];exact sum_le_sum (fun T h=>by rw [sq];exact mul_le_mul_of_nonneg_right (a T h) (absMass_nonneg T))

theorem total_abs_sq : ∑T∈supports,absMass T^2≤23040 :=
  (square_abs _ 24 (fun T _=>absMass_le T)).trans (mul_le_mul_of_nonneg_left total_abs (by decide))
theorem small_abs_sq : ∑T∈smalls,absMass T^2≤2376 :=
  (square_abs _ 6 (fun _ h=>small_max h)).trans (mul_le_mul_of_nonneg_left small_abs (by decide))

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Principal
