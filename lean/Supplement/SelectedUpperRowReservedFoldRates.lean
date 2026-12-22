module

public import Supplement.SelectedUpperRowReservedFoldCounts
public import Sarkozy.NormBoundsPaper.Eigen

/-! Sharp selected budgets for the restricted edge and the loss on seven cross collisions. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold
open Sarkozy.NormBoundsPaper Sarkozy.PartV Sarkozy.UpperRecords
variable {p : ℕ}

theorem paley_rate (hp : 10^14≤p) :
    rho p ≤ (√(p:ℝ))⁻¹*(1+4*(√(p:ℝ))⁻¹^2) := by
  let r := (√(p:ℝ))⁻¹
  have hp' : (10:ℝ)^14≤p := by exact_mod_cast hp
  have hr0 : 0≤r := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hr : r≤1/10000000 := RowFoldE.inv_sqrt_le hp
  have hq : r^2=(p:ℝ)⁻¹ := by rw [show r=(√(p:ℝ))⁻¹ from rfl,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have hsmall := pow_le_pow_left₀ hr0 hr 2
  have hden : 0<1-r^2 := by linarith
  have hfac : ((p:ℝ)+1)/((p:ℝ)-1)^2=r^2*(1+r^2)/(1-r^2)^2 := by
    rw [hq]
    field_simp
  have h := Real.sq_sqrt (div_nonneg (by positivity : (0:ℝ)≤p+1) (sq_nonneg ((p:ℝ)-1)))
  change (rho p)^2=((p:ℝ)+1)/((p:ℝ)-1)^2 at h
  rw [hfac] at h
  have hu : rho p≤r*(1+r^2)/(1-r^2) := by
    apply le_of_sq_le_sq _ (div_nonneg (mul_nonneg hr0 (by positivity)) hden.le)
    rw [h,div_pow,mul_pow]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    nlinarith only [sq_nonneg (r^2),mul_nonneg (sq_nonneg r)
      (show 0≤(1+r^2)^2-(1+r^2) by nlinarith only [sq_nonneg r,sq_nonneg (r^2)])]
  apply hu.trans
  change r*(1+r^2)/(1-r^2)≤r*(1+4*r^2)
  rw [div_le_iff₀ hden,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hr0
  nlinarith only [sq_nonneg r,mul_le_mul_of_nonneg_right hsmall (sq_nonneg r)]

theorem unary_rate (hp : 10^14≤p) :
    let r := (√(p:ℝ))⁻¹
    let t := 1/2-12/(p:ℝ)
    let d := 16/(p:ℝ)
    (rho p+(d/t)^2+0)/t ≤ 2*r+(1/100)*r^2 := by
  intro r t d
  have hr0 : 0≤r := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hr : r≤1/10000000 := RowFoldE.inv_sqrt_le hp
  have hq : (p:ℝ)⁻¹=r^2 := by rw [show r=(√(p:ℝ))⁻¹ from rfl,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have hr2 := pow_le_pow_left₀ hr0 hr 2
  have ht : t=1/2-12*r^2 := by dsimp only [t]; rw [div_eq_mul_inv 12, hq]
  have hd : d=16*r^2 := by dsimp only [d]; rw [div_eq_mul_inv,hq]
  have ht0 : 49/100≤t := by linarith
  have ht' : 0<t := by linarith
  have hr3 := mul_le_mul_of_nonneg_right hr (sq_nonneg r)
  have hr4 := mul_le_mul_of_nonneg_right hr2 (sq_nonneg r)
  have hq' : d/t≤33*r^2 := by
    rw [div_le_iff₀ ht',hd]
    nlinarith only [mul_le_mul_of_nonneg_right ht0 (sq_nonneg r),sq_nonneg r]
  have hsq := pow_le_pow_left₀ (div_nonneg (by rw [hd]; positivity) ht'.le) hq' 2
  have hρ := paley_rate hp
  change rho p≤r*(1+4*r^2) at hρ
  rw [div_le_iff₀ ht',ht]
  rw [ht] at hsq
  nlinarith only [hρ,hsq,hr3,hr4,sq_nonneg r]

theorem triple_rate (hp : 10^14≤p) :
    let r := (√(p:ℝ))⁻¹
    let c := 2*r+(1/100)*r^2
    let t := 1-40*r^2
    let d := 40*r^2
    let u := (191/10)*r^2
    (c+(d/t)^2+u)/t≤2*r+20*r^2 := by
  intro r c t d u
  have hr0 : 0≤r := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hr : r≤1/10000000 := RowFoldE.inv_sqrt_le hp
  have hr2 := pow_le_pow_left₀ hr0 hr 2
  have ht0 : 99/100≤t := by dsimp only [t]; linarith
  have ht' : 0<t := by linarith
  have hq : d/t≤41*r^2 := by
    rw [div_le_iff₀ ht']
    dsimp only [d]; nlinarith only [mul_le_mul_of_nonneg_right ht0 (sq_nonneg r),sq_nonneg r]
  have hsq := pow_le_pow_left₀ (div_nonneg (by dsimp only [d]; positivity) ht'.le) hq 2
  rw [div_le_iff₀ ht']
  dsimp only [c,t,d,u] at *
  nlinarith only [hsq,mul_le_mul_of_nonneg_right hr (sq_nonneg r),
    mul_le_mul_of_nonneg_right hr2 (sq_nonneg r),sq_nonneg r]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem matching_gates : ∀ k : Fin 310,
    let e := min (((entry k).prices false .F).cE) (bandRes k .F).h
    2≤e ∧ (20:ℚ)^2 ≤ (e-2)^2*((bandOf k).1:ℚ) := by decide +kernel

theorem matching_price [Fact p.Prime] (k : Fin 310) (hp : (bandOf k).1≤p) :
    let e := min ((((entry k).prices false .F).cE:ℝ)) ((bandRes k .F).h:ℝ)
    2*(√(p:ℝ))⁻¹+20*(√(p:ℝ))⁻¹^2 ≤ e*(√(p:ℝ))⁻¹ := by
  intro e
  obtain ⟨hs,hr⟩ := matching_gates k
  have hs' : 2≤e := by dsimp only [e]; exact_mod_cast hs
  have hr' := (Rat.cast_le (K:=ℝ)).mpr hr
  push_cast at hr'
  have hp' : ((bandOf k).1:ℝ)≤p := by exact_mod_cast hp
  have hprod : (20:ℝ)^2≤((e-2)*√(p:ℝ))^2 := by
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    exact hr'.trans (mul_le_mul_of_nonneg_left hp' (sq_nonneg _))
  have hlo := (sq_le_sq₀ (by norm_num : (0:ℝ)≤20) (mul_nonneg (sub_nonneg.mpr hs') (Real.sqrt_nonneg _))).mp hprod
  have hpos : 0<√(p:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)
  field_simp
  linarith

end Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold
