module

public import Supplement.FarBandPlan
public import Supplement.FarBandSoundGeometry

/-! Soundness of the constant-cardinality recurrence for the affine chord,
restart and positive-jump contributions to the band charge. -/

@[expose] public section

open Finset

namespace Sarkozy.RecordInduction.ChargeIntervals.Fixed

open Sarkozy.NumericalFields Sarkozy.PaperNumbers Sarkozy.HsumProof Sarkozy.Misc Sarkozy.PartV

private theorem log_fits {k : Fin 310} {b : ℕ}
    (hlog : ∀ j : ℕ, logX k j = ((b : ℝ) + (j : ℝ)/128) * Real.log 2) (j : ℕ) :
    Fits (farLog b j) (logX k j) := by
  rw [hlog, farLog]
  simpa using fits_times (fits_point ((b : ℚ) + (j : ℚ)/128)) fits_farLogTwo

private theorem width_fits {k : Fin 310} (hwidth : bandWidth k = Real.log 2 / 128) :
    Fits farWidth (bandWidth k) := by
  rw [hwidth, farWidth]
  convert fits_times (fits_point (1/128)) fits_farLogTwo using 1
  norm_num
  ring

private theorem fade_fits {k : Fin 310} (hw : Fits farWidth (bandWidth k)) :
    Fits farFade (Real.exp (-(bandWidth k)/2)) := by
  unfold farFade
  convert fits_exp (fits_times (fits_point (-1/2)) hw) using 1
  congr 1
  norm_num
  ring

private theorem rate_fits (n : ℕ) : Fits (farRate n) (2*decay*n) := by
  unfold farRate
  convert fits_point (2*aQ*n) using 1
  norm_num [aQ, decay]

noncomputable abbrev previousG (k : Fin 310) (j : ℕ) : ℝ :=
  if j=0 then 0 else gX k (j-1)

structure FarStateCorrect (k : Fin 310) (n j : ℕ) (total : ℝ) (s : FarState) : Prop where
  left : Fits s.u (logX k j)
  invLeft : Fits s.invU (logX k j)⁻¹
  radius : Fits s.radius (cellRadius k j)
  price : Fits s.price (runPrice k n j)
  previous : Fits s.previous (previousG k j)
  sum : Fits s.total total

private theorem initial_correct {k : Fin 310} {b prevN n start : ℕ}
    (hlog : ∀ j : ℕ, logX k j = ((b : ℝ) + (j : ℝ)/128) * Real.log 2)
    (hw : Fits farWidth (bandWidth k)) (hp : start ≠ 0 → bnc k (start-1) = prevN) :
    FarStateCorrect k n start 0 (farInitial b prevN n start) := by
  have hu := log_fits hlog start
  have hrad : Fits (exp (mul (pt (-1/8)) (farLog b start))) (Real.exp (-(logX k start)/8)) := by
    convert fits_exp (fits_times (fits_point (-1/8)) hu) using 1
    norm_num
    ring
  have hv := fits_plus hu hw
  rw [← logX_succ k start] at hv
  refine ⟨hu, fits_inv hu, ?_, fits_exp (fits_times (rate_fits n) hv), ?_, ?_⟩
  · rw [← cellRadius_eighth]
    exact fits_power hrad 4
  · change Fits (if start = 0 then _ else _) (if start=0 then 0 else _)
    split <;> rename_i h
    · simpa using fits_point 0
    · have hm : start - 1 + 1 = start := by omega
      have hn := hp h
      have hnbox : Fits (pt prevN) (prevN : ℝ) := by simpa using fits_point prevN
      simpa only [gX, cellG, cellPi, hn, hm, logX] using
        fits_quotient (fits_exp (fits_times (rate_fits prevN) hu)) hnbox
  · change Fits (pt 0) _
    simpa using fits_point 0

structure FarConfigCorrect (k : Fin 310) (n d : ℕ) (cfg : FarConfig) : Prop where
  invN : Fits cfg.invN (n : ℝ)⁻¹
  growth : Fits cfg.growth (Real.exp (2*decay*n*bandWidth k))
  left : Fits cfg.left (UpperPrice.chordLeft ((d:ℝ)/2-1) (bandWidth k))
  right : Fits cfg.right (UpperPrice.chordRight ((d:ℝ)/2-1) (bandWidth k))
  density : Fits cfg.density (1/2 + errK k)
  edge : Fits cfg.edge (2 * errK k)

private theorem config_correct {k : Fin 310} {b n d : ℕ} (hd : 2 ≤ d)
    (hlog : ∀ j : ℕ, logX k j = ((b : ℝ) + (j : ℝ)/128) * Real.log 2)
    (hw : Fits farWidth (bandWidth k)) : FarConfigCorrect k n d (farConfig b n d) := by
  let α := (d : ℝ)/2-1
  have hα : Fits (pt ((d : ℚ)/2-1)) α := by simpa [α] using fits_point ((d:ℚ)/2-1)
  have hz := fits_times hα hw
  have hf := fits_power (fade_fits hw) (d-2)
  have hpow : (Real.exp (-(bandWidth k)/2)) ^(d-2) = Real.exp (-(α*bandWidth k)) := by
    rw [← Real.exp_nat_mul, Nat.cast_sub hd]
    congr 1
    dsimp [α]
    ring
  rw [hpow] at hf
  have h₁ : Fits (pt 1) (1 : ℝ) := by simpa using fits_point 1
  have hfrac := fits_quotient (fits_minus h₁ (fits_times (fits_plus h₁ hz) hf)) hz
  have he : Fits (div (pt (2411/5000000)) (farLog b 0)) (errK k) := by
    convert fits_quotient (fits_point (2411/5000000)) (log_fits hlog 0) using 1
    unfold errK
    norm_num [logX]
    ring
  have hn : Fits (pt n) (n : ℝ) := by simpa using fits_point n
  refine ⟨fits_inv hn, fits_exp (fits_times (rate_fits n) hw), ?_, ?_, ?_, ?_⟩
  · exact fits_quotient (fits_minus (fits_minus h₁ hf) hfrac) hα
  · exact fits_quotient hfrac hα
  · have hhalf : Fits (pt (1/2)) (1/2 : ℝ) := by simpa using fits_point (1/2)
    exact fits_plus hhalf he
  · have htwo : Fits (pt 2) (2 : ℝ) := by simpa using fits_point 2
    exact fits_times htwo he

private theorem step_correct {k : Fin 310} {n d j : ℕ} {t : ℝ} {s : FarState} {cfg : FarConfig}
    (hc : FarConfigCorrect k n d cfg) (hs : FarStateCorrect k n j t s)
    (hw : Fits farWidth (bandWidth k)) (hn : bnc k j = n) :
    FarStateCorrect k n (j+1) (t + UpperPrice.chordCell decay d k j) (farStep cfg d s) := by
  have hv := fits_plus hs.left hw
  rw [← logX_succ k j] at hv
  have hprice : Fits s.price (piX k j) := by rw [cellPrice_factor k j n hn]; exact hs.price
  have hg : Fits (mul s.price cfg.invN) (gX k j) := by
    simpa only [gX, cellG, hn, div_eq_mul_inv] using fits_times hprice hc.invN
  have hj := fits_positivePart (fits_minus hg hs.previous)
  have hL := hc.left
  have hR := hc.right
  have hstep : bandWidth k = logX k (j+1) - logX k j := (UpperPrice.log_bx_step k j).symm
  rw [hstep] at hL hR
  refine ⟨hv, fits_inv hv, ?_, ?_, ?_, ?_⟩
  · rw [cellRadius_succ]
    exact fits_times hs.radius (fade_fits hw)
  · rw [runPrice_succ]
    exact fits_times hs.price hc.growth
  · simpa only [farStep, previousG, Nat.succ_ne_zero, ↓reduceIte, Nat.add_one_sub_one] using hg
  · apply fits_plus hs.sum
    simpa only [farStep, UpperPrice.chordCell, UpperPrice.cellJump, one_div, previousG] using
      fits_times (fits_power hs.radius (d-2))
        (fits_plus (fits_plus (fits_times (fits_times hprice hs.radius) hs.radius)
          (fits_times (fits_times hc.density hg) (fits_plus (fits_times hL hs.invLeft) (fits_times hR (fits_inv hv)))))
          (fits_times (fits_times hc.edge hj) hs.invLeft))

private theorem advance_correct {k : Fin 310} {n d : ℕ} {cfg : FarConfig}
    (hc : FarConfigCorrect k n d cfg) (hw : Fits farWidth (bandWidth k)) (len : ℕ)
    {s : FarState} {start : ℕ} {t : ℝ} (hs : FarStateCorrect k n start t s)
    (hn : ∀ i < len, bnc k (start+i) = n) :
    Fits (farAdvance cfg d len s).total (t + ∑ i ∈ range len, UpperPrice.chordCell decay d k (start+i)) := by
  induction len generalizing start t s with
  | zero => simpa only [farAdvance, sum_range_zero, add_zero] using hs.sum
  | succ len ih =>
    have hs' := step_correct hc hs hw (by simpa using hn 0 (Nat.zero_lt_succ _))
    have hn' (i : ℕ) (hi : i < len) : bnc k (start+1+i) = n := by
      simpa only [Nat.add_assoc, Nat.add_comm 1 i] using hn (i+1) (by omega)
    have h := ih hs' hn'
    rw [Finset.sum_range_succ']
    simpa only [farAdvance, Nat.add_assoc, Nat.add_comm 1, Nat.succ_eq_add_one, add_zero,
      add_left_comm, add_comm, add_assoc] using h

theorem farBlock_fits_of_log {k : Fin 310} {b prevN n d start len : ℕ}
    (hlog : ∀ j : ℕ, logX k j = ((b : ℝ) + (j : ℝ)/128) * Real.log 2)
    (hwidth : bandWidth k = Real.log 2 / 128) (hd : 2 ≤ d)
    (hn : ∀ i < len, bnc k (start+i) = n) (hp : start ≠ 0 → bnc k (start-1) = prevN) :
    Fits (farBlock b prevN n d start len) (∑ i ∈ range len, UpperPrice.chordCell decay d k (start+i)) := by
  have hw := width_fits hwidth
  simpa only [farBlock, zero_add] using advance_correct (config_correct hd hlog hw) hw len (initial_correct hlog hw hp) hn

end Sarkozy.RecordInduction.ChargeIntervals.Fixed
