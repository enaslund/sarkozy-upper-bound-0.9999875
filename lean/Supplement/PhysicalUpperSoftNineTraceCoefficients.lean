module

public import Supplement.PhysicalUpperSoftNineTracePrices

/-! Compute the quadratic and higher-star coefficients on the true row
supports. Each of the resulting rational sums is independent of the prime. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
open Finset Sarkozy.SpectralD Sarkozy.SpectralD.StarMatrix Sarkozy.SpectralC
open scoped BigOperators

def rowLeaves (D : Coeff) (i : I) : Finset (Finset I) :=
  ((univ.filter (fun j => D i j≠0)).powerset).filter (fun S => 2≤S.card)

def degreePrice (quadratic : Bool) (d : ℕ) : ℚ :=
  if d=2 then (if quadratic then 1 else 0) else (if quadratic then 0 else (d:ℚ)-1)

def coefficientPrice (D : Coeff) (quadratic : Bool) : ℚ :=
  ∑ i,∑ S ∈ rowLeaves D i, |∏ j ∈ S,D i j| * degreePrice quadratic S.card

private theorem restrict_leaves (D : Coeff) (i : I) (cost : ℕ → ℚ) :
    (∑ S ∈ supports I,|∏ j ∈ S,D i j| *cost S.card) =
      ∑ S ∈ rowLeaves D i,|∏ j ∈ S,D i j| *cost S.card := by
  classical
  have sub : rowLeaves D i ⊆ supports I := fun S h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  apply (sum_subset sub ?_).symm
  intro S hs hn
  have missing : ¬S ⊆ univ.filter (fun j => D i j≠0) :=
    fun h => hn (mem_filter.mpr ⟨mem_powerset.mpr h,(mem_filter.mp hs).2⟩)
  obtain ⟨j,hj,hzero⟩ := not_subset.mp missing
  have hz : D i j=0 := by simpa using hzero
  rw [prod_eq_zero hj hz,abs_zero,zero_mul]

theorem rowPrice_cast (D : Coeff) (b : Bool) :
    rowPrice (fun i j => (D i j:ℝ)) (fun d => (degreePrice b d:ℝ))=(coefficientPrice D b:ℝ) := by
  unfold rowPrice coefficientPrice
  have eq : (∑ i,∑ S ∈ supports I,|∏ j ∈ S,D i j| *degreePrice b S.card) =
      ∑ i,∑ S ∈ rowLeaves D i,|∏ j ∈ S,D i j| *degreePrice b S.card :=
    sum_congr rfl fun i _ => restrict_leaves D i _
  rw [←eq]
  push_cast
  rfl

theorem rowPrice_higher (p : ℕ) (D : Coeff) :
    rowPrice (fun i j => (D i j:ℝ)) (higherCost p) = (coefficientPrice D false:ℝ)*rp p := by
  rw [←rowPrice_cast]
  unfold rowPrice
  simp only [sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun S hs => ?_
  have hd : 2≤S.card := (mem_filter.mp hs).2
  have hn : ¬S.card≤1 := by omega
  by_cases he : S.card=2 <;> simp [higherCost,aConst,hn,he,degreePrice,mul_assoc]

theorem rowPrice_mass (p : ℕ) (D : Coeff) :
    rowPrice (fun i j => (D i j:ℝ)) (aConst p) =
      (coefficientPrice D true:ℝ)*(p:ℝ)⁻¹ + (coefficientPrice D false:ℝ)*rp p := by
  rw [←rowPrice_cast,←rowPrice_cast]
  unfold rowPrice
  simp only [sum_mul,←sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun S hs => ?_
  have hd : 2≤S.card := (mem_filter.mp hs).2
  have hn : ¬S.card≤1 := by omega
  by_cases he : S.card=2 <;> simp [aConst,hn,he,degreePrice,mul_assoc]

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars
