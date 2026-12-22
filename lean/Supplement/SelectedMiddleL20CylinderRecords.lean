module

public import Supplement.SelectedMiddleL20CylinderData

/-! Witnesses, covers and coefficient bounds for the 148 chamber cylinders. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Cylinder
open Finset Sarkozy.Labellings Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.L20Cap
set_option maxHeartbeats 4800000
set_option maxRecDepth 32000

def F (d : Data) := Ex16 \ (P d ∪ A d)
def integerPrice (d : Data) := 2^((d.e+1)/2)
def mass (i : Row) := 2 ^ (F (data i)).card

theorem valid (i : Row) : IsClassDatum Ex16 (P (data i),A (data i)) := by
  unfold IsClassDatum; revert i; decide +kernel

theorem witness (i : Row) : IsWitness Ex16 (P (data i)) (A (data i)) (W (data i)) := by
  constructor <;> revert i <;> decide +kernel

theorem cover (i : Row) : IsCover Ex16 (P (data i)) (A (data i)) (W (data i)) (X (data i)) (Y (data i)) := by
  constructor <;> revert i <;> decide +kernel

theorem exposure : ∀ i : Row,
    cmpEx G6 (F (data i)) (witV (W (data i))) (witW (W (data i))) (X (data i)) (Y (data i))=(data i).e := by
  decide +kernel

private def avQ (n : ℕ) : ℚ := (2^(n+1)-1)/(n+1)
private noncomputable def occupancyQ (d : Data) : ℚ :=
  let U := univ \ (witV (W d) ∪ X d)
  let T := univ \ (witW (W d) ∪ Y d)
  (∑ a ∈ X d, (2:ℚ)^cmpHx (F d) a * avQ (nbrCount G6 (X d) a)) +
    (∑ a ∈ U, (2:ℚ)^(cmpHx (F d) a + (rowsDeg0 G6 a - nbrCount G6 U a)) * avQ (nbrCount G6 U a)) +
    (∑ a ∈ Y d, (2:ℚ)^cmpHz (F d) a * avQ (nbrCount G6 (Y d) a)) +
    (∑ a ∈ T, (2:ℚ)^(cmpHz (F d) a + (rowsDeg0 G6 a - nbrCount G6 T a)) * avQ (nbrCount G6 T a))

theorem occupancy (i : Row) :
    cmpOc G6 (F (data i)) (witV (W (data i))) (witW (W (data i))) (X (data i)) (Y (data i)) ≤ 76 := by
  have h0 : ∀ j : Row, occupancyQ (data j) ≤ ((data j).o:ℚ) ∧ (data j).o ≤ 76 := by decide +kernel
  have h : ((occupancyQ (data i):ℚ):ℝ)≤ 76 := by
    apply le_trans (b:=((data i).o:ℝ)) <;> first | exact_mod_cast (h0 i).1 | exact_mod_cast (h0 i).2
  push_cast [occupancyQ,avQ] at h
  simpa only [cmpOc,av] using h

theorem price_sq : ∀ i : Row, 2^(data i).e ≤ (integerPrice (data i))^2 := by decide +kernel
theorem price_sum : ∑ i : Row, integerPrice (data i)=1559 := by decide +kernel
theorem total_mass : ∑ i : Row, mass i=65467 := by decide +kernel

end Sarkozy.RecordInduction.MiddleRoot.L20.Cylinder
