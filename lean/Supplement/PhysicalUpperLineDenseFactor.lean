module

public import Supplement.PhysicalUpperLineDenseNorm

/-! A sparse rational sum-of-squares certificate for a realified dense
merge Schur complement. Both its entries and its nonnegative weights
are checked in the kernel. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge
open Finset Matrix Nine.Soft
open scoped BigOperators ComplexOrder
variable {n : ℕ}
abbrev Column (n : ℕ) := ℚ × List (Fin n × ℚ)

def coefficient (l : Column n) (i : Fin n) : ℚ := (l.2.lookup i).getD 0
def term (l : Column n) (i j : Fin n) : ℚ :=
  let x := coefficient l i
  if x=0 then 0 else x*l.1*coefficient l j

def factorEntry (L : List (Column n)) (i j : Fin n) : ℚ := (L.map (fun l=>term l i j)).sum

theorem factor_form (L : List (Column n)) (x : Fin n→ℝ) :
    (∑ i,∑ j,((factorEntry L i j:ℚ):ℝ)*x i*x j) =
    (L.map (fun l => (l.1:ℝ)*(∑ i,(coefficient l i:ℝ)*x i)^2)).sum := by
  induction L with
  | nil => simp [factorEntry]
  | cons c cs ih =>
    have t (i j) : term c i j=coefficient c i*c.1*coefficient c j := by by_cases h : coefficient c i=0 <;> simp [term,h]
    simp only [factorEntry,List.map_cons,List.sum_cons,Rat.cast_add,add_mul,sum_add_distrib] at ih ⊢
    rw [ih]
    congr 1
    simp only [t,Rat.cast_mul,pow_two,sum_mul,mul_sum]
    exact sum_congr rfl fun i _=>sum_congr rfl fun j _=>by ring

theorem factor_nonnegative (A : PSD.Table n) (L : List (Column n)) (hL : ∀ l∈L,0≤l.1)
    (eq : ∀ i j,PSD.entry A i j=factorEntry L i j) (x : Fin n→ℝ) : 0≤PSD.form A x := by
  unfold PSD.form
  simp_rw [eq]
  rw [factor_form]
  apply List.sum_nonneg
  intro a ha
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ha
  exact mul_nonneg (by exact_mod_cast hL l hl) (sq_nonneg _)

end Sarkozy.RecordInduction.UpperRepair.DenseMerge
