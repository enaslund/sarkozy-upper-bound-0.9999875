module
public import Supplement.PhysicalUpperLineDenseLowArmMixed
public import Supplement.PhysicalUpperLineDenseHighMixture

/-! The exact corrected marginal equations control the chart means of the
products of each potential with a centred test. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low
open Finset Sarkozy.F7Repair Sarkozy.Recentering Sarkozy.Cuts
variable {X : Type*} [Fintype X]

theorem paired_rep (Q ν : FiniteLaw (X×X)) (A B : X→ℝ)
    (rep : ∀ x y,Q.weight (x,y)=ν.weight (x,y)*(1+A x+B y)) (f g : X→ℝ) :
    High.paired Q f g=High.paired ν f g+High.paired ν (fun x=>A x*f x) g+
      High.paired ν f (fun y=>B y*g y) := by
  simp only [High.paired,FiniteLaw.expect,←sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨x,y⟩ _
  rw [rep]
  ring

theorem expect_transfer (μ η : FiniteLaw X) (A f : X→ℝ) {c d : ℝ} (c0 : 0≤c) (d0 : 0≤d)
    (weight : ∀ x,|η.weight x-μ.weight x|≤c*μ.weight x) (bound : ∀ x,|A x|≤d) :
    |η.expect (fun x=>A x*f x)-μ.expect (fun x=>A x*f x)|≤c*d*nrm μ f := by
  have e : nrm μ (fun x=>|f x|)=nrm μ f := by
    rw [←High.sqrt_energy,←High.sqrt_energy]
    simp only [sq_abs]
  have h: μ.expect (fun x=>|f x|)≤nrm μ f :=
    (le_abs_self _).trans ((abs_expect_le_nrm μ _).trans_eq e)
  calc _ ≤ ∑ x,c*d*(μ.weight x*|f x|) := by
         simp only [FiniteLaw.expect,←sum_sub_distrib,←sub_mul]
         apply (abs_sum_le_sum_abs ..).trans
         apply sum_le_sum
         intro x _
         simp only [abs_mul]
         exact (mul_le_mul (weight x) (mul_le_mul_of_nonneg_right (bound x) (abs_nonneg _))
           (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg c0 (μ.nonneg _))).trans_eq (by ring)
       _ = c*d*μ.expect (fun x=>|f x|) := by rw [FiniteLaw.expect,mul_sum]
       _ ≤ _ := mul_le_mul_of_nonneg_left h (mul_nonneg c0 d0)

theorem potential_charge {x y a c t : ℝ} {Y A C T : ℝ} (equ : t=y+a+c)
    (transfer : |a-x|≤A) (target : |t|≤T) (raw : |y|≤Y) (cross : |c|≤C) : |x|≤T+Y+C+A := by
  obtain ⟨l1,h1⟩:=abs_le.mp transfer
  obtain ⟨l2,h2⟩:=abs_le.mp target
  obtain ⟨l3,h3⟩:=abs_le.mp raw
  obtain ⟨l4,h4⟩:=abs_le.mp cross
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low
