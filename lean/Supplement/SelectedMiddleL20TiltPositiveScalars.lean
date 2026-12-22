module

public import Supplement.SelectedMiddleL20TiltPositiveData

/-! Propagation of the positive chamber prices to every prime in the
piece. The old normalized row is multiplied by its actual normalizer
before forming the new law, so its normalizer cancels exactly. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Positive
open Completions.Midpoint (amplitude)
open SelectedPrice (weightMass)

theorem row_scalar {r R Q t Z m : ℝ} (hr : 0≤r) (hR : r≤R) (ht : 0≤t)
    (D0 : 0<1-23*R) (Z0 : 0<1-70*Q) (hZ : 1-70*Q ≤ Z)
    (m0 : 0<weightMass Q t) (hm : weightMass Q t ≤ m) :
    ((1+t^2)*(Z*(r*(amplitude R/(1-23*R))))+2*t*(r*(1609476/1000000+1070*r))+t^2*(1522*r^2))/(Z*m) ≤
      r*rowCoefficient Q R t := by
  have zpos := Z0.trans_le hZ
  have mpos := m0.trans_le hm
  have R0 := hr.trans hR
  let A := (1+t^2)*(amplitude R/(1-23*R))
  let B (s : ℝ) := 2*t*(1609476/1000000+1070*s)+1522*t^2*s
  have A0 : 0≤A := by unfold A amplitude; positivity
  have B0 : 0≤B r := by unfold B; positivity
  have B1 : B r ≤ B R := by unfold B; gcongr
  have q : (A+B r/Z)/m ≤ (A+B R/(1-70*Q))/weightMass Q t := by
    apply (div_le_div_of_nonneg_right _ mpos.le).trans
    · exact div_le_div_of_nonneg_left (add_nonneg A0 (div_nonneg (B0.trans B1) Z0.le)) m0 hm
    · exact add_le_add_right ((div_le_div_of_nonneg_left B0 Z0 hZ).trans
        (div_le_div_of_nonneg_right B1 Z0.le)) A
  apply LE.le.trans_eq _ rfl
  calc _ = r*((A+B r/Z)/m) := by unfold A B; field_simp; ring
       _ ≤ r*((A+B R/(1-70*Q))/weightMass Q t) := mul_le_mul_of_nonneg_left q hr
       _ = _ := rfl

theorem centered_scalar {r R Q t Z m : ℝ} (hr : 0≤r) (hR : r≤R) (ht : 0≤t)
    (Z0 : 0<1-70*Q) (hZ : 1-70*Q ≤ Z) (m0 : 0<weightMass Q t) (hm : weightMass Q t ≤ m) :
    ((1+t^2)*(17*r)+2*t*(258*r)+t^2*(1522*r^2))/(Z*m) ≤ r*centeredCoefficient Q R t := by
  let B (s : ℝ) := (1+t^2)*17+2*t*258+1522*t^2*s
  have b : B r ≤ B R := by unfold B; gcongr
  have h0 : 0≤B r := by unfold B; positivity
  have hd := mul_le_mul hZ hm m0.le (Z0.trans_le hZ).le
  have hD := mul_pos Z0 m0
  have h := (div_le_div_of_nonneg_left h0 hD hd).trans (div_le_div_of_nonneg_right b hD.le)
  calc _ = r*(B r/(Z*m)) := by unfold B; ring
       _ ≤ r*(B R/((1-70*Q)*weightMass Q t)) := mul_le_mul_of_nonneg_left h hr
       _ = _ := rfl

theorem final_scalar {r R e c B : ℝ} (_hr : 0≤r) (hR : r≤R) (hc : 0≤c)
    (hC : R*c<1) (gate : e^2/(1-R*c) ≤ B) :
    (r*e)^2/(1-r*c) ≤ B*r^2 := by
  have h := mul_le_mul_of_nonneg_right hR hc
  have d : 0<1-R*c := sub_pos.mpr hC
  have de : 1-R*c ≤ 1-r*c := by linarith only [h]
  have ratio := (div_le_div_of_nonneg_left (sq_nonneg e) d de).trans gate
  rw [mul_pow]
  calc r^2*e^2/(1-r*c) = (e^2/(1-r*c))*r^2 := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right ratio (sq_nonneg _)

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Positive
