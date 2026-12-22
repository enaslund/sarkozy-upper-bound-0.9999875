module

public import Supplement.SelectedStarArmBounds

/-! The leading three-arm skew estimate on the uniform law of a physical half. -/
@[expose] public section
namespace Sarkozy.RecordInduction.VerifiedFold.Leading

open Finset Sarkozy.PrimeGram Sarkozy.MiddleRecords Sarkozy.TraceMixing Sarkozy.SignedEstimates Sarkozy.SignedComponents
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "pF" => (Fintype.card F : ℝ)
local notation "H" => F → F → F → ℝ
local notation "T" => Fin 3 → F

theorem raw_bound (hR : ringChar F ≠ 2) (h3 : Fintype.card F%4=3) (t : ℝ) (f g : H) :
    |hIP f (arm t (condExp0 g))-hIP g (arm t (condExp0 f))| ≤
      (armPrice F t+2*|-(1+t)/(pF-1)| *√(pF⁻¹))*(hSize f*hSize g) := by
  let P (v : H) := lift₀ (condExp0 v)
  let c := 2*|-(1+t)/(pF-1)| *√(pF⁻¹)
  have hn (v : H) : 0 ≤ hSize v := Real.sqrt_nonneg _
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have off (u v : H) : |hIP (perp₀ u) (arm t (condExp0 v))| ≤
      armPrice F t*(hSize (perp₀ u)*hSize (P v)) := by
    refine (hIP_bound _ _).trans ?_
    calc _ ≤ hSize (perp₀ u)*(armPrice F t*hSize (P v)) :=
           mul_le_mul_of_nonneg_left (arm_size hR h3 t _) (hn _)
         _ = _ := by ring
  have d := compressed_skew hR h3 t (condExp0 f) (condExp0 g)
  have hd : |hIP (P f) (arm t (condExp0 g))-hIP (P g) (arm t (condExp0 f))| ≤ c*(hSize f*hSize g) :=
    d.trans (mul_le_mul_of_nonneg_left (mul_le_mul (lift_le hR f) (lift_le hR g) (hn _) (hn _)) hc)
  have ho := (abs_sub _ _).trans (add_le_add (off f g) (off g f))
  rw [←mul_add] at ho
  have ho' := ho.trans (mul_le_mul_of_nonneg_left (cross_size hR f g) (Real.sqrt_nonneg _))
  have e : hIP f (arm t (condExp0 g))-hIP g (arm t (condExp0 f)) =
      (hIP (perp₀ f) (arm t (condExp0 g))-hIP (perp₀ g) (arm t (condExp0 f))) +
      (hIP (P f) (arm t (condExp0 g))-hIP (P g) (arm t (condExp0 f))) := by
    rw [hIP_split f,hIP_split g]; dsimp only [P]; ring
  rw [e,add_mul]
  exact (abs_add_le _ _).trans (add_le_add ho' hd)

def onHalf (f : T → ℝ) : H := fun s a b => f (half3 s a b)

theorem sum_onHalf (f : T → ℝ) : hfSum (onHalf f) = ∑ x,hfI x*f x := by
  rw [PrimeGram.sum_triple]
  unfold hfSum
  apply sum_congr rfl; intro s _
  apply sum_congr rfl; intro a _
  apply sum_congr rfl; intro b _
  have e : fibre0 s a b ↔ HF ![s,a,b] := by rw [HF_tri,fibre0]; tauto
  by_cases h : fibre0 s a b
  · simp only [h,↓reduceIte,hfI,e.mp h,one_mul]; rfl
  · simp only [h,↓reduceIte,hfI,mt e.mpr h,zero_mul]

private theorem half_count (hR : ringChar F ≠ 2) : Hcard (F:=F) = pF*fibreSize F := by
  rw [Hcard_eq hR,fibreSize]; ring

theorem uniform_size (hR : ringChar F ≠ 2) (f : T → ℝ) :
    √(Enu (fun x => f x^2)) = √((pF*fibreSize F)⁻¹)*hSize (onHalf f) := by
  have hp : 0 < pF := Nat.cast_pos.mpr Fintype.card_pos
  have hd := fibreSize_pos hR
  have e : hIP (onHalf f) (onHalf f) = hfSum (onHalf (fun x => f x^2)) := by
    apply hf_congr; intro s a b _; simp only [onHalf,sq]
  rw [hSize,e,sum_onHalf,←Real.sqrt_mul (inv_nonneg.mpr (mul_nonneg hp.le hd.le))]
  rw [Enu,←sum_div,half_count hR,div_eq_inv_mul]

private theorem uniform_form (hR : ringChar F ≠ 2) (h3 : Fintype.card F%4=3)
    (t : ℝ) (f g : T → ℝ) :
    E2 (Lt t) f g = (pF*fibreSize F)⁻¹*
      (hIP (onHalf f) (arm t (condExp0 (onHalf g)))-hIP (onHalf g) (arm t (condExp0 (onHalf f)))) := by
  have e (K : T → T → ℝ) :
      hfSum2 (fun s a b v c d => K (half3 s a b) (half3 v c d)) =
      ∑ x,hfI x*(∑ y,hfI y*K x y) := by
    unfold hfSum2
    change hfSum (onHalf (fun x => hfSum (onHalf (K x)))) = _
    simp only [sum_onHalf]
  have he := Lt_form hR h3 t (onHalf f) (onHalf g)
  have eq := e (fun x y => f x*Lt t x y*g y)
  change hfSum2 _ = _ at eq
  unfold onHalf at he
  rw [eq] at he
  change _ = _*hIP (onHalf f) (arm t (condExp0 (onHalf g))) -
    _*hIP (onHalf g) (arm t (condExp0 (onHalf f))) at he
  rw [←mul_sub] at he
  rw [←he,E2,half_count hR]
  simp only [mul_sum]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _
  ring

theorem uniform_bound (hR : ringChar F ≠ 2) (h3 : Fintype.card F%4=3) (t : ℝ) (f g : T → ℝ) :
    |E2 (Lt t) f g| ≤
      (armPrice F t+2*|-(1+t)/(pF-1)| *√(pF⁻¹))*(√(Enu (fun x => f x^2))*√(Enu (fun x => g x^2))) := by
  have hp : 0 < pF := Nat.cast_pos.mpr Fintype.card_pos
  have hc := inv_nonneg.mpr (mul_nonneg hp.le (fibreSize_pos hR).le)
  rw [uniform_form hR h3,abs_mul,abs_of_nonneg hc,uniform_size hR,uniform_size hR]
  refine (mul_le_mul_of_nonneg_left (raw_bound hR h3 t _ _) hc).trans_eq ?_
  linear_combination -(armPrice F t+2*|-(1+t)/(pF-1)| *√(pF⁻¹))*
    (hSize (onHalf f)*hSize (onHalf g))*Real.sq_sqrt hc

end Sarkozy.RecordInduction.VerifiedFold.Leading
