module

public import Supplement.PhysicalSelectedSignedDecomposition
public import Sarkozy.FoldSymSkew.Prime

/-! The two star arms of an individual fold record have independent
coefficients. The reference frame charges the larger squared arm norm. -/
@[expose] public section
namespace Sarkozy.RecordInduction.VerifiedFold.Component

open Finset Matrix Sarkozy.PrimeGram Sarkozy.FoldSymSkew

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
local notation "pF" => (Fintype.card F : ℝ)

noncomputable def starForm (m : (Fin 3 → F) → ℝ) (a b : Fin 3 → ℝ) (f g : (Fin 3 → F) → ℝ) :=
  (∑ i, a i * uip (Ba m i f) (Wa m g)) - ∑ i, b i * uip (Wa m f) (Ba m i g)

omit [Field F] [DecidableEq F] in
private theorem arm_bound (a : Fin 3 → ℝ) (v : Fin 3 → F → ℝ) (z : F → ℝ)
    (ha : ∑ i, a i^2 ≤ 3) :
    |∑ i, a i * uip (v i) z| ≤ √3 * (√(∑ i, uip (v i) (v i)) * √(uip z z)) := by
  have hb : 0 ≤ ∑ i, uip (v i) (v i) := sum_nonneg fun _ _ => uip_self_nonneg _
  have hz := uip_self_nonneg z
  have h := sum_mul_sq_le_sq_mul_sq univ a (fun i => uip (v i) z)
  have hn : (∑ i, (uip (v i) z)^2) ≤ (∑ i, uip (v i) (v i)) * uip z z := by
    rw [sum_mul]
    exact sum_le_sum fun i _ => uip_cs _ _
  apply abs_le.mpr (abs_le_of_sq_le_sq' _ (by positivity))
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt hb,Real.sq_sqrt hz]
  exact h.trans (mul_le_mul ha hn (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))

theorem star_bound {Γ : ℝ} {m : (Fin 3 → F) → ℝ} (hΓ : 0 ≤ Γ)
    {a b : Fin 3 → ℝ} (ha : ∑ i, a i^2 ≤ 3) (hb : ∑ i, b i^2 ≤ 3)
    {f g : (Fin 3 → F) → ℝ} (hf : FrameAt m Γ f) (hg : FrameAt m Γ g) :
    |starForm m a b f g| ≤ √3 * Γ * (√pF)⁻¹ * (√(mip m f f)*√(mip m g g)) := by
  let B (u : (Fin 3 → F) → ℝ) := ∑ i, uip (Ba m i u) (Ba m i u)
  let W (u : (Fin 3 → F) → ℝ) := uip (Wa m u) (Wa m u)
  have hB (u) : 0 ≤ B u := sum_nonneg fun _ _ => uip_self_nonneg _
  have hW (u) : 0 ≤ W u := uip_self_nonneg _
  have hp : 0 < pF := Nat.cast_pos.mpr Fintype.card_pos
  have hs : 0 < √pF := Real.sqrt_pos.mpr hp
  have hM : |starForm m a b f g| ≤ √3 * (√(B f)*√(W g) + √(W f)*√(B g)) := by
    unfold starForm
    have hL := arm_bound a (fun i => Ba m i f) (Wa m g) ha
    have hR := arm_bound b (fun i => Ba m i g) (Wa m f) hb
    rw [show (∑ i, b i * uip (Wa m f) (Ba m i g)) = ∑ i, b i * uip (Ba m i g) (Wa m f) from
      sum_congr rfl fun i _ => by rw [uip_comm]]
    exact (abs_sub _ _).trans ((add_le_add hL hR).trans_eq (by unfold B W; ring))
  have hpB (u) : 0 ≤ pF*B u := mul_nonneg hp.le (hB _)
  have hsum := Real.sum_sqrt_mul_sqrt_le (s := (univ : Finset (Fin 2)))
    (f := ![pF*B f,W f]) (g := ![W g,pF*B g]) (by intro i; fin_cases i <;> first | exact hpB _ | exact hW _)
    (by intro i; fin_cases i <;> first | exact hpB _ | exact hW _)
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at hsum
  have hf' : pF*B f+W f ≤ Γ*mip m f f := by simpa only [FrameAt,add_comm,B,W] using hf
  have hg' : W g+pF*B g ≤ Γ*mip m g g := hg
  have hsum' := hsum.trans (mul_le_mul (Real.sqrt_le_sqrt hf') (Real.sqrt_le_sqrt hg')
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [Real.sqrt_mul hp.le,Real.sqrt_mul hp.le,Real.sqrt_mul hΓ,Real.sqrt_mul hΓ] at hsum'
  have he : √Γ*√(mip m f f)*(√Γ*√(mip m g g)) = Γ*(√(mip m f f)*√(mip m g g)) := by
    rw [show √Γ*√(mip m f f)*(√Γ*√(mip m g g)) = (√Γ*√Γ)*(√(mip m f f)*√(mip m g g)) by ring,
      Real.mul_self_sqrt hΓ]
  rw [he] at hsum'
  refine hM.trans ?_
  rw [show √3*Γ*(√pF)⁻¹*(√(mip m f f)*√(mip m g g)) =
    √3*((Γ*(√(mip m f f)*√(mip m g g)))/√pF) by ring]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  rw [le_div_iff₀ hs]
  linarith only [hsum']

end Sarkozy.RecordInduction.VerifiedFold.Component
