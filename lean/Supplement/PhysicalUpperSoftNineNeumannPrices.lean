module

public import Supplement.PhysicalUpperSoftNineCenteredTransport
public import Supplement.PhysicalUpperSoftNineJointSup

/-! Scalar bounds for positivity of the additive repair at every physical
prime from the first published upper anchor. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
open Finset Sarkozy.Cuts Sarkozy.SpectralC Sarkozy.Labellings Sarkozy.UpperComparison Sarkozy.Extraction

private theorem budget_range {p : ℕ} [Fact p.Prime] (hp : 2^47 ≤ p) (c : ℕ × ℕ)
    (bounds : c.1 ≤ 60  ∧  c.2 ≤ 1201) : 0 ≤ budget p c  ∧  budget p c ≤ 1/100000 := by
  rw [budget_eq]
  have r := Frame.radius hp
  have q := pow_le_pow_left₀ r.1 r.2 2
  rw [Sarkozy.SpectralD.rp_sq] at q
  have ax : (c.1:ℝ) ≤ 60 := by exact_mod_cast bounds.1
  have bx : (c.2:ℝ) ≤ 1201 := by exact_mod_cast bounds.2
  have r0 := r.1
  constructor
  · positivity
  · linarith only [mul_le_mul ax r.2 r.1 (by norm_num),mul_le_mul bx q (by positivity) (by norm_num)]

theorem floor_range {p : ℕ} [Fact p.Prime] (hp : 2^47 ≤ p) (k : Fin 3) (soft : Bool) :
    let d := if soft then newFloor p k else oldFloor p k
    99997/100000 ≤ d  ∧  d ≤ 1 := by
  let c := if soft then newCap k else oldCap k
  let t := if soft then newTraceTable k else oldTraceTable k
  let n := if soft then newRestPrice k else oldRestPrice k
  have r := (Frame.radius hp).1
  have a := budget_range hp c (by cases soft <;> fin_cases k <;> decide +kernel)
  have b := budget_range hp (halfCap k) (by fin_cases k <;> decide +kernel)
  have err : massError p t n ≤ 1/500000 := channel_errors hp k soft
  have c₁ : 0 ≤ t.1  ∧  0 ≤ t.2.1 := by cases soft <;> fin_cases k <;> decide +kernel
  have e0 : 0 ≤ massError p t n := by
    have h : 0 ≤ (t.1:ℝ) := by exact_mod_cast c₁.1
    have j : 0 ≤ (t.2.1:ℝ) := by exact_mod_cast c₁.2
    unfold massError
    positivity
  have lower := mul_le_mul (show (99999:ℝ)/100000 ≤ 1-budget p c by linarith) (show (99999:ℝ)/100000 ≤ 1-budget p (halfCap k) by linarith) (by norm_num) (by linarith : 0 ≤ 1-budget p c)
  have lo := mul_le_mul lower (show (499999:ℝ)/500000 ≤ 1-massError p t n by linarith) (by norm_num) (by linarith : 0 ≤ (1-budget p c)*(1-budget p (halfCap k)))
  have hi := mul_le_mul (mul_le_mul (show 1-budget p c ≤ 1 by linarith) (show 1-budget p (halfCap k) ≤ 1 by linarith) (by linarith) zero_le_one)
    (show 1-massError p t n ≤ 1 by linarith) (by linarith) (by norm_num)
  have out : 99997/100000 ≤ marginalFloor p k c t n  ∧  marginalFloor p k c t n ≤ 1 :=
    ⟨by unfold marginalFloor; linarith only [lo],by unfold marginalFloor; linarith only [hi]⟩
  cases soft <;> exact out

noncomputable def deficitPrice (p : ℕ) (k : Fin 3) : ℝ := (oldFloor p k*newFloor p k)⁻¹-1

theorem repair_price_bounds {p : ℕ} [Fact p.Prime] (hp : 2^47 ≤ p) (k : Fin 3) :
    (0 ≤ deficitPrice p k  ∧  deficitPrice p k ≤ 1/1000)  ∧ 
    (0 ≤ supPrice p k  ∧  supPrice p k ≤ 1000)  ∧  (0 ≤ invPrice p k  ∧  invPrice p k ≤ 1/100000) := by
  have a : 99997/100000 ≤ oldFloor p k  ∧  oldFloor p k ≤ 1 := floor_range hp k false
  have b : 99997/100000 ≤ newFloor p k  ∧  newFloor p k ≤ 1 := floor_range hp k true
  have speed := Frame.radius hp
  have q := pow_le_pow_left₀ speed.1 speed.2 2
  rw [Sarkozy.SpectralD.rp_sq] at q
  have d0 : 0<oldFloor p k := by linarith
  have d1 : 0<newFloor p k := by linarith
  have prod := mul_pos d0 d1
  have min' := mul_le_mul a.1 b.1 (by norm_num) d0.le
  have max' := mul_le_mul a.2 b.2 d1.le zero_le_one
  let t := newTraceTable k
  let n := newRestPrice k
  let z := 1-massError p t n
  have err : massError p t n ≤ 1/500000 := channel_errors hp k true
  have zlo : 499999/500000 ≤ z := by dsimp [z]; linarith
  have zp : 0<z := by linarith
  have nc : n ≤ 10000 := by fin_cases k <;> decide +kernel
  have tc : 0 ≤ t.2.2  ∧  t.2.2 ≤ 13 := by fin_cases k <;> decide +kernel
  have t0 : 0 ≤ (t.2.2:ℝ) := by exact_mod_cast tc.1
  have t1 : (t.2.2:ℝ) ≤ 13 := by exact_mod_cast tc.2
  have n0 : 0 ≤ (n/p:ℝ) := by positivity
  have n1 : (n/p:ℝ) ≤ 10000*(1/8000000:ℝ)^2 := by
    rw [div_eq_mul_inv]
    exact mul_le_mul (by exact_mod_cast nc) q (by positivity) (by norm_num)
  have u0 : 0 ≤ marginalPrice p t n := div_nonneg (add_nonneg (mul_nonneg t0 speed.1) n0) zp.le
  have u1 : marginalPrice p t n ≤ 1/100000 := by
    apply (div_le_iff₀ zp).mpr
    unfold marginalError
    linarith only [mul_le_mul t1 speed.2 speed.1 (by norm_num),n1,zlo]
  have rest : (n/p:ℝ)/z ≤ 1/10000000 := (div_le_iff₀ zp).mpr (by linarith only [n1,zlo])
  have ss : supportSize k ≤ 19 := by fin_cases k <;> decide +kernel
  have size : (2:ℝ)^supportSize k ≤ 2^19 := pow_le_pow_right₀ (by norm_num) ss
  have sqrtCap : Real.sqrt ((2:ℝ)^supportSize k/z) ≤ 800 :=
    (Real.sqrt_le_iff).mpr ⟨by norm_num,(div_le_iff₀ zp).mpr (by linarith only [size,zlo])⟩
  refine ⟨⟨?_,?_⟩,⟨div_nonneg (Real.sqrt_nonneg _) d1.le,?_⟩,⟨?_,?_⟩⟩
  · unfold deficitPrice
    rw [←one_div,sub_nonneg,le_div_iff₀ prod]
    linarith only [max']
  · unfold deficitPrice
    rw [←one_div,sub_le_iff_le_add,div_le_iff₀ prod]
    linarith only [min']
  · exact (div_le_iff₀ d1).mpr (by linarith only [sqrtCap,b.1])
  · change 0 ≤ (newFloor p k)⁻¹*((n/p:ℝ)/z+(marginalPrice p t n)^2)
    positivity
  · change (newFloor p k)⁻¹*((n/p:ℝ)/z+(marginalPrice p t n)^2) ≤ _
    rw [mul_comm,←div_eq_mul_inv,div_le_iff₀ d1]
    linarith only [pow_le_pow_left₀ u0 u1 2,rest,b.1]

end Sarkozy.RecordInduction.UpperRepair.Nine.Soft.Stars.Insertion
