module

public import Supplement.SelectedSignedPinnedMass
public import Sarkozy.UpperReference.UpperStars

/-! The asymmetric Schur estimate for the query removed from the signed fold. -/
@[expose] public section
namespace Sarkozy.RecordInduction.VerifiedFold.Pinned

open Finset Sarkozy.PrimeGram Sarkozy.SignedComponents Sarkozy.SignedEstimates
  Sarkozy.SignedDecompCrude Sarkozy.Recentering Sarkozy.MainFinal2

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "pF" => (Fintype.card F : ℝ)

private noncomputable def halfLaw (hR : ringChar F ≠ 2) (h19 : 19 ≤ Fintype.card F) :
    FiniteLaw (Fin 3 → F) where
  weight x := hfI x / Hcard (F := F)
  nonneg x := div_nonneg (by unfold hfI; split <;> norm_num) (Hcard_pos hR h19).le
  total := by
    rw [←sum_div]
    have hI : (∑ x, hfI (F := F) x) = Hcard (F := F) := by
      unfold Hcard Hset hfI
      rw [card_filter]
      push_cast
      rfl
    rw [hI,div_self (Hcard_pos hR h19).ne']

private theorem physical_schur (hR : ringChar F ≠ 2) (h19 : 19 ≤ Fintype.card F)
    (K : (Fin 3 → F) → (Fin 3 → F) → ℝ) {ρ γ : ℝ} (hr : 0 ≤ ρ) (hc : 0 ≤ γ)
    (hrow : ∀ x, HF x → (∑ y, if HF y then |K x y| else 0) ≤ ρ*Hcard (F := F))
    (hcol : ∀ y, HF y → (∑ x, if HF x then |K x y| else 0) ≤ γ*Hcard (F := F))
    (f g : (Fin 3 → F) → ℝ) :
    |E2 K f g| ≤ √(ρ*γ)*(√(Enu (fun x => f x^2))*√(Enu (fun y => g y^2))) := by
  let μ := halfLaw hR h19
  let M (x y : Fin 3 → F) := if HF x ∧ HF y then |K x y| else 0
  have hM x y : 0 ≤ M x y := by dsimp only [M]; split <;> positivity
  have hH := Hcard_pos (F := F) hR h19
  have weight (w) : μ.weight w = hfI w/Hcard (F := F) := rfl
  have weighted (x y) : hfI x * M x y = (if HF y then (if HF x then |K x y| else 0) else 0) := by
    by_cases hx : HF x <;> by_cases hy : HF y <;> simp [M,hfI,hx,hy]
  have hr' x : μ.expect (M x) ≤ ρ := by
    unfold FiniteLaw.expect
    simp only [weight,div_mul_eq_mul_div,←sum_div,div_le_iff₀ hH]
    by_cases hx : HF x
    · convert hrow x hx using 1
      apply sum_congr rfl; intro y _
      by_cases hy : HF y <;> simp [M,hfI,hx,hy]
    · simp [M,hx]; exact mul_nonneg hr hH.le
  have hc' y : μ.expect (fun x => M x y) ≤ γ := by
    unfold FiniteLaw.expect
    simp only [weight,div_mul_eq_mul_div,←sum_div,div_le_iff₀ hH,weighted]
    by_cases hy : HF y
    · simpa only [ite_eq_left hy] using hcol y hy
    · simp only [ite_eq_right hy,sum_const_zero]; exact mul_nonneg hc hH.le
  have norm (u : (Fin 3 → F) → ℝ) : Recentering.nrm μ (fun x => |u x|) = √(Enu (fun x => u x^2)) := by
    unfold Recentering.nrm Recentering.ip FiniteLaw.expect Enu
    simp only [weight,←sq,sq_abs,div_mul_eq_mul_div]
  have hs := UpperReference.UpperStars.schur_kernel μ μ M hM hr' hc' (fun x => |f x|) (fun y => |g y|)
  rw [norm,norm,mul_assoc] at hs
  have hb : |E2 K f g| ≤ μ.expect (fun x => μ.expect (fun y => |f x| * M x y * |g y|)) := by
    unfold E2 FiniteLaw.expect
    simp only [mul_sum,weight]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro x _
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro y _
    by_cases hx : HF x <;> by_cases hy : HF y <;> simp [hfI,M,hx,hy,abs_mul,abs_div,abs_of_pos hH]
    ring_nf
    exact le_rfl
  exact hb.trans ((le_abs_self _).trans hs)

theorem signed_removed_sharp (hR : ringChar F ≠ 2) (h3 : Fintype.card F % 4=3)
    (hp : 2^24 ≤ Fintype.card F) : RemovedBound (F := F) tPaper (5/3) := by
  have hp' : (16777216:ℝ) ≤ pF := by exact_mod_cast hp
  have hp0 : 0 < pF := by linarith
  have h19 : 19 ≤ Fintype.card F := (by decide : 19 ≤ 2^24).trans hp
  have rr (x : Fin 3 → F) (hx : HF x) : (∑ y, if HF y then |Krq tPaper x y| else 0) ≤
      ((11/5)/pF)*Hcard (F := F) := by
    apply (row_mass hR tPaper tPaper_nonneg tPaper_le_one hx).trans
    rw [Hcard_eq hR]
    field_simp
    norm_num [tPaper]
    nlinarith [mul_nonneg (sub_nonneg.mpr hp') (by linarith : 0 ≤ pF-1),
      mul_nonneg hp0.le (by linarith : 0 ≤ pF-1)]
  have cc (y : Fin 3 → F) (hy : HF y) : (∑ x, if HF x then |Krq tPaper x y| else 0) ≤
      ((63/50)/pF)*Hcard (F := F) := by
    apply (col_mass hR h3 tPaper tPaper_nonneg tPaper_le_one hy).trans
    rw [Hcard_eq hR]
    field_simp
    norm_num [tPaper]
    nlinarith [mul_nonneg (sub_nonneg.mpr hp') (by linarith : 0 ≤ pF-1),
      mul_nonneg hp0.le (by linarith : 0 ≤ pF-1)]
  intro f g
  apply (physical_schur hR h19 _ (by positivity) (by positivity) rr cc f g).trans
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  field_simp
  norm_num

end Sarkozy.RecordInduction.VerifiedFold.Pinned
