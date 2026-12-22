module

public import Supplement.SelectedMiddleCollisionEntryBounds

/-! The physical five-feature synthesis operator and its adjoint on mean-zero field functions. -/

@[expose] public section

namespace Sarkozy.RecordInduction.VerifiedFold

open Finset Sarkozy.PrimeGram Sarkozy.SignedComponents
open Sarkozy.MiddleRecords (a5 b5 gamma5 b5_le_a5 schur_weighted_form)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "pF" => (Fintype.card F : ℝ)

noncomputable def collisionSynthesis (U : Fin 5 → F → ℝ) (x : Fin 3 → F) : ℝ :=
  ∑ a, featureWeight x a * U a (x (featureCoord a))

private theorem Enu_sum {ι : Type} [Fintype ι] (u : ι → (Fin 3 → F) → ℝ) :
    Enu (fun x => ∑ i, u i x) = ∑ i, Enu (u i) := by
  unfold Enu
  simp only [mul_sum,sum_div]
  exact sum_comm

private theorem synthesis_expand (U : Fin 5 → F → ℝ) :
    Enu (fun x => (collisionSynthesis U x)^2) = ∑ a, ∑ b, featureGram a b (U a) (U b) := by
  unfold featureGram
  simp_rw [←Enu_sum]
  congr 1; funext x
  unfold collisionSynthesis
  rw [sq,sum_mul]
  simp only [mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

/-- The physical five-feature synthesis norm bound of the conditional-collision lemma. -/
theorem collisionSynthesis_bound (hR : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3)
    (h19 : 19 ≤ Fintype.card F) (U : Fin 5 → F → ℝ) (hU : ∀ a, ∑ v, U a v = 0) :
    Enu (fun x => (collisionSynthesis U x)^2) ≤
      gamma5 (1/pF) (1/√pF) * ∑ a, uip (U a) (U a) := by
  have hp : (19:ℝ) ≤ pF := by exact_mod_cast h19
  have hq : 0 ≤ 1/pF := by positivity
  have hr : 0 ≤ 1/√pF := by positivity
  have hq5 : 1/pF ≤ 1/5 := by apply one_div_le_one_div_of_le (by norm_num); linarith
  have h1 : 0 < 1-1/pF := by linarith
  have h2 : 0 < 1-2*(1/pF) := by linarith
  have hqr : 1/pF ≤ 1/√pF := by
    apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith))
    exact (Real.sqrt_le_iff).mpr ⟨by linarith,by nlinarith [mul_nonneg (by linarith : 0 ≤ pF-1) (by linarith : 0 ≤ pF)]⟩
  have hb : 0 ≤ smallEntry pF := by unfold smallEntry b5; positivity
  have hba : smallEntry pF ≤ largeEntry pF := b5_le_a5 hq hq5 hqr
  have ha := hb.trans hba
  have hn (i j : Fin 5) : 0 ≤ featureBudget pF i j := by
    fin_cases i <;> fin_cases j <;> first | exact hb | exact ha | exact zero_le_one
  let G := gamma5 (1/pF) (1/√pF)
  have hG : G = 1+2*largeEntry pF+2*smallEntry pF := rfl
  have hrow (i : Fin 5) : ∑ j, featureBudget pF i j * (1:ℝ) ≤ G * 1 := by
    rw [hG]; fin_cases i <;> simp [featureBudget,Fin.sum_univ_five] <;> linarith
  let w (i : Fin 5) := fieldLength (U i)
  have hsch := schur_weighted_form (featureBudget pF) (fun _ => 1) hn (featureBudget_symm pF)
    (fun _ => one_pos) (show 0 ≤ G by rw [hG]; positivity) hrow w w
  have hs (i) : w i ^2 = uip (U i) (U i) := Real.sq_sqrt (uip_self_nonneg _)
  rw [hsum_aux] at hsch
  simp only [hs] at hsch
  rw [synthesis_expand]
  calc _ ≤ ∑ a, ∑ b, featureBudget pF a b * (w a * w b) := by
          exact sum_le_sum fun a _ => sum_le_sum fun b _ =>
            (le_abs_self _).trans (featureGram_all hR h3 h19 U hU a b)
       _ = ∑ a, w a * ∑ b, featureBudget pF a b * w b := by
          simp only [mul_sum]
          exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
       _ ≤ _ := (le_abs_self _).trans hsch
where
  hsum_aux : ∀ (R : ℝ) (t : Fin 5 → ℝ), R*√(∑ i, t i ^2)*√(∑ i, t i ^2) = R * ∑ i, t i ^2 :=
    fun R t => by rw [mul_assoc,Real.mul_self_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]

private theorem centered_sum_zero (f : (Fin 3 → F) → ℝ) (a : Fin 5) :
    ∑ v, centeredPinMarginal f a v = 0 := by
  have hp : pF ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [centeredPinMarginal,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ hp,sub_self]

private theorem pin_adjoint (f : (Fin 3 → F) → ℝ) (U : Fin 5 → F → ℝ) :
    Enu (fun x => f x * collisionSynthesis U x) = ∑ a, ∑ v, U a v * pinMarginal f a v := by
  simp only [collisionSynthesis,mul_sum,Enu_sum]
  refine sum_congr rfl fun a _ => ?_
  unfold pinMarginal Enu
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp [mul_ite,ite_div]
  ring

private theorem pin_adjoint_self (f : (Fin 3 → F) → ℝ) :
    Enu (fun x => f x * collisionSynthesis (centeredPinMarginal f) x) =
      ∑ a, ∑ v, (centeredPinMarginal f a v)^2 := by
  rw [pin_adjoint]
  refine sum_congr rfl fun a _ => ?_
  let m := (∑ v, pinMarginal f a v)/pF
  have h (v : F) : centeredPinMarginal f a v * pinMarginal f a v =
      (centeredPinMarginal f a v)^2 + centeredPinMarginal f a v * m := by
    dsimp [centeredPinMarginal,m]; ring
  simp only [h,sum_add_distrib,←sum_mul,centered_sum_zero,zero_mul,add_zero]

/-- The adjoint of the five physical coordinate maps has the published Γ₅/p square-energy bound. -/
theorem centeredPin_energy (hR : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3)
    (h19 : 19 ≤ Fintype.card F) (f : (Fin 3 → F) → ℝ) :
    (∑ v, ∑ a, (centeredPinMarginal f a v)^2) ≤
      (gamma5 (1/pF) (1/√pF) / pF) * Enu (fun x => (f x)^2) := by
  let U := centeredPinMarginal f
  let S := collisionSynthesis U
  let T := ∑ a, ∑ v, (U a v)^2
  let G := gamma5 (1/pF) (1/√pF)
  let m (x : Fin 3 → F) := hfI x / Hcard (F := F)
  have hH := PrimeGram.Hcard_pos (F := F) hR h19
  have hm (x) : 0 ≤ m x := div_nonneg (hfI_nonneg' x) hH.le
  have e (u v : (Fin 3 → F) → ℝ) : mip m u v = Enu (fun x => u x * v x) := by
    unfold mip Enu
    exact sum_congr rfl fun x _ => by dsimp [m]; ring
  have hcs := mip_sq_le hm f S
  rw [e,e,e] at hcs
  have had : Enu (fun x => f x * S x) = T := pin_adjoint_self f
  rw [had] at hcs
  have hsy := collisionSynthesis_bound hR h3 h19 U (centered_sum_zero f)
  have he : (∑ a, uip (U a) (U a)) = T/pF := by
    unfold uip T
    simp only [←sq,←mul_sum,div_eq_mul_inv,mul_comm (∑ _, _)]
  change Enu (fun x => S x ^2) ≤ G * _ at hsy
  rw [he] at hsy
  have hN : 0 ≤ Enu (fun x => (f x)^2) :=
    sum_nonneg fun x _ => div_nonneg (mul_nonneg (hfI_nonneg' x) (sq_nonneg _)) hH.le
  have hT : 0 ≤ T := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  simp only [←sq] at hcs
  have hp : (19:ℝ) ≤ pF := by exact_mod_cast h19
  have hq5 : 1/pF ≤ 1/5 := by apply one_div_le_one_div_of_le (by norm_num); linarith
  have h1 : 0 < 1-1/pF := by linarith
  have h2 : 0 < 1-2*(1/pF) := by linarith
  have hG : 0 ≤ G := by dsimp [G,gamma5,a5,b5]; positivity
  rw [sum_comm]
  change T ≤ G/pF * _
  rcases hT.eq_or_lt with hz | ht
  · rw [←hz]; exact mul_nonneg (div_nonneg hG (Nat.cast_nonneg _)) hN
  · apply le_of_mul_le_mul_right (a := T) _ ht
    have hh := hcs.trans (mul_le_mul_of_nonneg_left hsy hN)
    exact (le_of_eq (by ring)).trans (hh.trans (le_of_eq (by ring)))

/-- The complete sharp estimate for the no-cross portion of the centered middle-fold kernel. -/
theorem collisionNoCross_sharp (hR : ringChar F ≠ 2) (h3 : Fintype.card F % 4 = 3)
    (h19 : 19 ≤ Fintype.card F) (f g : (Fin 3 → F) → ℝ) (hf : Enu f = 0) (hg : Enu g = 0) :
    |E2 collisionNoCross f g| ≤ ((56119/10000) * (gamma5 (1/pF) (1/√pF) / pF)) *
      (√(Enu (fun x => f x^2)) * √(Enu (fun x => g x^2))) := by
  have hH := PrimeGram.Hcard_pos (F := F) hR h19
  let D := gamma5 (1/pF) (1/√pF)/pF
  have hp : (19:ℝ) ≤ pF := by exact_mod_cast h19
  have hq5 : 1/pF ≤ 1/5 := by apply one_div_le_one_div_of_le (by norm_num); linarith
  have h1 : 0 < 1-1/pF := by linarith
  have h2 : 0 < 1-2*(1/pF) := by linarith
  have hD : 0 ≤ D := by dsimp [D,gamma5,a5,b5]; positivity
  have h (u : (Fin 3 → F) → ℝ) := Real.sqrt_le_sqrt (centeredPin_energy hR h3 h19 u)
  have hb := mul_le_mul (h f) (h g) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [Real.sqrt_mul hD,Real.sqrt_mul hD] at hb
  refine (collisionNoCross_norm hf hg).trans ((mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 56119/10000)).trans (le_of_eq ?_))
  change _ = (56119/10000 * D) * _
  have hd := Real.mul_self_sqrt hD
  linear_combination (56119/10000) * √(Enu (fun x => f x ^2)) * √(Enu (fun x => g x ^2)) * hd

end Sarkozy.RecordInduction.VerifiedFold
