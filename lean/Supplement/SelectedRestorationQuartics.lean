module

public import Supplement.SelectedRestorationCensusBounds

/-! Transfer exact integer sign tests to the real quartic restoration margins.
Indices are zero-based and repetitions are allowed. -/
@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Restoration.Census

abbrev Quartet := Fin 33 × Fin 33 × Fin 33 × Fin 33

def four {α : Type*} [Mul α] (f : Fin 33 → α) (q : Quartet) :=
  (f q.1 * f q.2.1) * (f q.2.2.1 * f q.2.2.2)

def totalMass (q : Quartet) := four (fun i => (data i).mass) q
def capNum (f : Fin 33 → ℕ) (q : Quartet) := four (fun i => (f i)^2) q
def massDen : ℕ := massScale^4
def capDen : ℕ := expScale^8

noncomputable def raw (final : Bool) (q : Quartet) : ℝ :=
  1 - (four (cap final) q-1) * (four (fun i => ((data i).mass:ℝ)/massScale) q-1)

private theorem four_mono (q : Quartet) {f g : Fin 33 → ℝ}
    (hf : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) : four f q ≤ four g q := by
  have two (x y : Fin 33) : f x*f y ≤ g x*g y := mul_le_mul (h x) (h y) (hf y) ((hf x).trans (h x))
  exact mul_le_mul (two _ _) (two _ _) (mul_nonneg (hf _) (hf _))
    (mul_nonneg ((hf _).trans (h _)) ((hf _).trans (h _)))

private theorem mass_scaled (q : Quartet) :
    four (fun i => ((data i).mass:ℝ)/massScale) q = (totalMass q:ℝ)/massDen := by
  simp only [four,totalMass,massDen,Nat.cast_mul,Nat.cast_pow,div_eq_mul_inv]
  ring

private theorem total_mass_lower (q : Quartet) : (massDen:ℝ) ≤ (totalMass q:ℝ) := by
  have h := four_mono q (f:=fun _ => (massScale:ℝ)) (g:=fun i => ((data i).mass:ℝ))
    (fun _ => Nat.cast_nonneg _) (fun i => by exact_mod_cast (masses_checked i).1)
  change _ ≤ (totalMass q:ℝ)
  simpa only [massDen,totalMass,four,Nat.cast_pow,Nat.cast_mul,pow_succ,pow_zero,one_mul,mul_assoc] using h

theorem quartic_cap_interval (final : Bool) (q : Quartet) :
    (capNum (low final) q:ℝ) ≤ (capDen:ℝ)*four (cap final) q ∧
    (capDen:ℝ)*four (cap final) q ≤ (capNum (high final) q:ℝ) := by
  let c := cap final
  let k (i : Fin 33) := (expScale:ℝ)^2*c i
  have lo := four_mono q (f:=fun i => (low final i:ℝ)^2) (g:=k)
    (fun _ => sq_nonneg _) (fun i => (cap_interval final i).1)
  have hi := four_mono q (f:=k) (g:=fun i => (high final i:ℝ)^2)
    (fun i => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (fun i => (cap_interval final i).2)
  have scaled : four k q = (capDen:ℝ)*four c q := by
    simp only [k,four,capDen,Nat.cast_pow]; ring
  rw [scaled] at lo hi
  simpa only [capNum,four,Nat.cast_mul,Nat.cast_pow,c] using And.intro lo hi

def lowerNegative (final : Bool) (q : Quartet) : Bool :=
  let C := capNum (low final) q
  decide (C*massDen + capDen*totalMass q < C*totalMass q)

def upperPositive (final : Bool) (q : Quartet) : Bool :=
  let C := capNum (high final) q
  decide (C*totalMass q < C*massDen + capDen*totalMass q)

private theorem raw_scaled (final : Bool) (q : Quartet) :
    raw final q * ((capDen:ℝ)*massDen) =
      ((capDen:ℝ)*four (cap final) q)*(massDen:ℝ) + (capDen:ℝ)*(totalMass q:ℝ) -
        ((capDen:ℝ)*four (cap final) q)*(totalMass q:ℝ) := by
  unfold raw
  rw [mass_scaled]
  have hn : (massDen:ℝ) ≠ 0 := by norm_num [massDen,massScale]
  field_simp
  ring

theorem negative_of_lower {final : Bool} {q : Quartet} (h : lowerNegative final q) : raw final q < 0 := by
  let K : ℝ := (capDen:ℝ)*four (cap final) q
  let lowN : ℝ := capNum (low final) q
  have signed : lowN*(massDen:ℝ)+(capDen:ℝ)*(totalMass q:ℝ) < lowN*(totalMass q:ℝ) := by
    dsimp only [lowN]
    exact_mod_cast of_decide_eq_true h
  have gap : lowN ≤ K := (quartic_cap_interval final q).1
  have scale : (0:ℝ) < (capDen:ℝ)*massDen := by norm_num [capDen,expScale,massDen,massScale]
  have neg : raw final q * ((capDen:ℝ)*massDen) < 0 := by
    rw [raw_scaled]
    change K*_ + _ - K*_ < 0
    nlinarith only [signed,mul_nonneg (sub_nonneg.mpr gap) (sub_nonneg.mpr (total_mass_lower q))]
  exact lt_of_not_ge fun nonnegative => (mul_nonneg nonnegative scale.le).not_gt neg

theorem positive_of_upper {final : Bool} {q : Quartet} (h : upperPositive final q) : 0 < raw final q := by
  let K : ℝ := (capDen:ℝ)*four (cap final) q
  let highN : ℝ := capNum (high final) q
  have signed : highN*(totalMass q:ℝ) < highN*(massDen:ℝ)+(capDen:ℝ)*(totalMass q:ℝ) := by
    dsimp only [highN]
    exact_mod_cast of_decide_eq_true h
  have gap : K ≤ highN := (quartic_cap_interval final q).2
  have scale : (0:ℝ) < (capDen:ℝ)*massDen := by norm_num [capDen,expScale,massDen,massScale]
  apply (mul_pos_iff_of_pos_right scale).mp
  rw [raw_scaled]
  change 0 < K*_ + _ - K*_
  nlinarith only [signed,mul_nonneg (sub_nonneg.mpr gap) (sub_nonneg.mpr (total_mass_lower q))]

end Sarkozy.RecordInduction.Selected.Restoration.Census
