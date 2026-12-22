module

public import Supplement.SelectedUpperRowLayerMiddleMass
public import Supplement.SelectedUpperRowLayerMiddleGraph

/-! For the full one-layer L field the normalized middle log ratio is at
most 55000/p, below its printed budget in each of the 310 bands. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Middle
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.FiveType.TwoCoord
  Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperRecords Sarkozy.JointRows Sarkozy.Labellings
  Sarkozy.BlockRows Sarkozy.BlockInputs
open LayerCycles (X chart)
variable {p : ℕ} [Fact p.Prime]

private theorem support (E D : FiniteLaw (Fin 3→X p)) (h : GamSupported E D) (b : X p)
    (he : (nuOf E).weight b=0) : (nuOf D).weight b=0 := by
  by_contra q
  obtain ⟨w,nz,eq⟩ := (map_weight_ne_zero D (fun ω=>ω 1) b).mp q
  apply nz
  rw [factor_of_gam E D h w,eq,he]
  ring

private theorem normalized {A : Type} [Fintype A] (η ν : FiniteLaw A) {c d : ℝ} (c0 : 0<c) (d0 : 0≤d)
    (h : ∀b,η.weight b≤c*(1+d)*ν.weight b ∧ c*ν.weight b≤(1+d)*η.weight b)
    (b : A) (hb : ν.weight b≠0) :
    Real.exp (-(2*d)) ≤ η.weight b/ν.weight b ∧ η.weight b/ν.weight b≤Real.exp (2*d) := by
  have cross (y z : A) : η.weight y*ν.weight z≤Real.exp (2*d)*(η.weight z*ν.weight y) := by
    have p := mul_le_mul (h y).1 (h z).2 (mul_nonneg c0.le (ν.nonneg z))
      (mul_nonneg (mul_nonneg c0.le (by linarith)) (ν.nonneg y))
    apply (le_of_mul_le_mul_left (a:=c) _ c0)
    have e : (1+d)^2≤Real.exp (2*d) := by
      rw [two_mul,Real.exp_add,←pow_two]
      exact pow_le_pow_left₀ (by linarith only [d0]) (by linarith only [Real.add_one_le_exp d]) 2
    have K := mul_le_mul_of_nonneg_right e (mul_nonneg c0.le (mul_nonneg (η.nonneg z) (ν.nonneg y)))
    linarith only [p,K]
  rw [Real.exp_neg]
  exact RowCounts.mass_bounds η ν (Real.exp_pos _) cross b hb

theorem physical (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (TV : Target.TwoVariable)
    (n : TailNonempty p) (b : X p) (he : (nuOf (LayerCycles.E n)).weight b≠0) :
    Real.exp (-(55000/(p:ℝ))) ≤ midDens (LayerCycles.E n) (F n) b ∧
      midDens (LayerCycles.E n) (F n) b ≤ Real.exp (55000/(p:ℝ)) := by
  let E := LayerCycles.E n
  let D := F n
  let c := factor n
  let t := 1+27500/(p:ℝ)
  have c0 : 0<c := factor_pos n
  have h20 : (2:ℝ)^20≤p := by exact_mod_cast (by norm_num : 2^20≤10^14).trans hp
  have supp : GamSupported E D := (tail_upperDatumHyp p W h20 n).one0 .L |>.supp
  have point (y : X p) : (nuOf D).weight y≤c*t*(nuOf E).weight y ∧ c*(nuOf E).weight y≤t*(nuOf D).weight y := by
    by_cases outside : (nuOf E).weight y=0
    · simp only [outside,support E D supp y outside,mul_zero,le_refl,and_self]
    have pos := (OrderedMiddle.reserved hp W n (le_refl _) y outside).1
    rw [midDens_eq_ratio E D supp outside] at pos
    have inside : (nuOf D).weight y≠0 := fun q=>by rw [q,zero_div] at pos;exact (Real.exp_pos _).not_ge pos
    let μ := flatRef hp h3 W (chart p y) (LayerCycles.middle_inj n y outside)
    let z := fun s=>RowsA.mass μ (Coll.rawKer s)
    have scale := physical_scale hp h3 W n y outside inside
    change (nuOf D).weight y*z matchSign=c*((nuOf E).weight y*z sign) at scale
    obtain ⟨F0,E0,upper,lower⟩ := mass_comparison hp h3 W TV (chart p y) (LayerCycles.middle_inj n y outside)
    change 0<z matchSign at E0
    change 0<z sign at F0
    change z sign≤t*z matchSign at upper
    change z matchSign≤t*z sign at lower
    constructor
    · apply (mul_le_mul_iff_left₀ E0).mp
      linarith only [scale,mul_le_mul_of_nonneg_left upper (mul_nonneg c0.le ((nuOf E).nonneg y))]
    · apply (mul_le_mul_iff_left₀ F0).mp
      linarith only [scale,mul_le_mul_of_nonneg_left lower ((nuOf D).nonneg y)]
  rw [midDens_eq_ratio E D supp he]
  have H := normalized (nuOf D) (nuOf E) c0 (show 0≤27500/(p:ℝ) by positivity) point b he
  rwa [show 2*(27500/(p:ℝ))=55000/p by ring] at H

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem prices : ∀k : Fin 310,(55000:ℚ)/(bandOf k).1 ≤ ((entry k).prices false .L).ell := by decide +kernel

theorem selected (k : Fin 310) (lo : (bandOf k).1≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (TV : Target.TwoVariable)
    (n : TailNonempty p) (b : X p) (he : (nuOf (LayerCycles.E n)).weight b≠0) :
    Real.exp (-(((entry k).prices false .L).ell:ℝ)) ≤ midDens (LayerCycles.E n) (F n) b ∧
      midDens (LayerCycles.E n) (F n) b ≤ Real.exp ((entry k).prices false .L).ell := by
  have low : (0:ℝ)<(bandOf k).1 := by exact_mod_cast (by norm_num : 0<10^14).trans_le (RowFoldE.band_prices k).1
  have price := (Rat.cast_le (K:=ℝ)).mpr (prices k)
  push_cast at price
  have bound := (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤55000) low (show ((bandOf k).1:ℝ)≤p by exact_mod_cast lo)).trans price
  have H := physical ((RowFoldE.band_prices k).1.trans lo) h3 W TV n b he
  exact ⟨(Real.exp_le_exp.mpr (neg_le_neg bound)).trans H.1,H.2.trans (Real.exp_le_exp.mpr bound)⟩

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Middle
