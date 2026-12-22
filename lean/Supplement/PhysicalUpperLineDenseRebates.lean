module

public import Supplement.PhysicalUpperLineDenseGeometry

/-! The printed dense-merge rebates hold throughout the finite bands.
The proof uses rational outer bounds at the least prime P₃, with a
single conservative hidden-feature count valid for both orientations. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge
open Sarkozy.PartV

noncomputable def density (r q : ℝ) := 16/(1-10*r-295*q)
noncomputable def frame (r q : ℝ) := 1+71*Real.sqrt ((9*r+21*q)^2+q*(density r q-1))/(1-q)
noncomputable def hiddenSize (n : ℕ) (r q : ℝ) := Real.sqrt (n*q*(density r q-1)/(1-q))

def rebate (v : Fin 3) (sk : Bool) : ℚ :=
  if isRL v then (if sk then 0.7233 else 1.4661) else (if sk then 0.6778 else 0.7102)

private theorem coefficient_prices : ∀ (v : Fin 3) (s : Bool),
    rebate v s < cap v false s - 1.000052 * cap v true s -
      cap v false s * (2*1.000026*0.0000042+0.0000042^2) ∧
    0 ≤ cap v false s ∧ 0 ≤ cap v true s := by decide +kernel

private theorem envelopes (r q : ℝ) (n : ℕ) (hn : n≤210)
    (rq : 0≤q) (qr : q≤0.0000000000000055) (rr : 0≤r) (rs : r≤0.000000074) :
    frame r q ≤ 1.000052 ∧ √(frame r q) ≤ 1.000026 ∧ hiddenSize n r q ≤ 0.0000042 := by
  have dpos : 0<1-10*r-295*q := by linarith
  have d : density r q ≤16.00002 := by
    apply (div_le_iff₀ dpos).mpr
    linarith
  have one : 1 ≤ density r q := by
    apply (le_div_iff₀ dpos).mpr
    linarith
  have hprod : q*(density r q-1) ≤ 0.0000000000000055*15.00002 :=
    mul_le_mul qr (by linarith) (by linarith) (by norm_num)
  have denom : 0<1-q := by linarith
  have sq : (9*r+21*q)^2 ≤ (9*0.000000074+21*0.0000000000000055)^2 := by
    apply pow_le_pow_left₀ (by positivity) (by linarith)
  have sr : √((9*r+21*q)^2+q*(density r q-1)) ≤ 0.000000732 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · linarith
  have g : frame r q ≤ 1.000052 := by
    unfold frame
    have h : 71*√((9*r+21*q)^2+q*(density r q-1))/(1-q) ≤ 0.000052 := by
      apply (div_le_iff₀ denom).mpr
      linarith
    linarith
  refine ⟨g,Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩,?_⟩
  have hn' : (n:ℝ) ≤210 := by exact_mod_cast hn
  have hh : n*(q*(density r q-1)) ≤ 210*(0.0000000000000055*15.00002) :=
    mul_le_mul hn' hprod (mul_nonneg rq (by linarith)) (by norm_num)
  unfold hiddenSize
  apply Real.sqrt_le_iff.mpr
  constructor
  · norm_num
  · apply (div_le_iff₀ denom).mpr
    rw [mul_assoc]
    linarith

/-- Subtract the visible and hidden synthesis allowances from the specified
full-price formula. This inequality applies at every prime above P₃. -/
theorem rebate_lt (v : Fin 3) (s : Bool) (p n : ℕ) (hp : P3≤p) (hn : n≤210) :
    let q := (p:ℝ)⁻¹
    let r := √q
    let g := frame r q
    let h := hiddenSize n r q
    (rebate v s : ℝ) < (cap v false s:ℝ)-g*(cap v true s:ℝ)-
      (cap v false s:ℝ)*(2*√g*h+h^2) := by
  let q := (p:ℝ)⁻¹
  have hp' : (167*2^40:ℝ) ≤ p := by exact_mod_cast hp
  have pp : 0<(p:ℝ) := by linarith
  have qp : 0≤q := inv_nonneg.mpr pp.le
  have qs : q≤0.00000000000000546 := by
    dsimp only [q]; rw [←one_div]; apply (div_le_iff₀ pp).mpr; linarith
  have rs : √q ≤0.000000074 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  obtain ⟨g,gs,h⟩ := envelopes (√q) q n hn qp (by linarith) (Real.sqrt_nonneg _) rs
  obtain ⟨_,cs,cv⟩ := coefficient_prices v s
  have base : (rebate v s:ℝ) < (cap v false s:ℝ)-1.000052*(cap v true s:ℝ)-
      (cap v false s:ℝ)*(2*1.000026*0.0000042+0.0000042^2) := by fin_cases v <;> cases s <;> norm_num [rebate,cap,isRL]
  have sf : 0 ≤ (cap v false s:ℝ) := by exact_mod_cast cs
  have sv : 0 ≤ (cap v true s:ℝ) := by exact_mod_cast cv
  have hn0 : 0≤hiddenSize n (√q) q := Real.sqrt_nonneg _
  apply base.trans_le
  change _ ≤ (cap v false s:ℝ)- frame (√q) q * (cap v true s:ℝ) - _
  gcongr

end Sarkozy.RecordInduction.UpperRepair.DenseMerge
