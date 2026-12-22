module

public import Supplement.LowBandPlan
public import Supplement.ChargeFixedExp

/-! The interval calculation uses the original band budget, both actual floor
cardinalities and the previous normalized price on the shared boundary. -/

@[expose] public section

open Finset

namespace Sarkozy.RecordInduction.ChargeIntervals.Fixed

open Sarkozy.Certificates Sarkozy.PartV Sarkozy.HsumProof Sarkozy.PaperNumbers
  Sarkozy.NumericalFields Sarkozy.Misc Sarkozy.UpperRecords

theorem fits_log {j n : ℕ} (hn : 0 < n) (h : logOK j n = true) :
    Fits (bound (logBracket j).lo (logBracket j).hi) (Real.log n) := by
  obtain ⟨hl,hu⟩ := Bool.and_eq_true_iff.mp h
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  exact fits_bound ((Real.le_log_iff_exp_le hp).mpr (by simpa using of_below (fits_exp (fits_point _)) hl))
    ((Real.log_le_iff_le_exp hp).mpr (by simpa using of_above (fits_exp (fits_point _)) hu))

noncomputable abbrev logX (k : Fin 310) (j : ℕ) := Real.log (bx k j)
noncomputable abbrev piX (k : Fin 310) := cellPi decay (bx k) (bnc k)
noncomputable abbrev gX (k : Fin 310) := cellG decay (bx k) (bnc k)

structure CellCorrect (k : Fin 310) (j : ℕ) (c : Cell) : Prop where
  left : Fits c.u (logX k j)
  right : Fits c.v (logX k (j+1))
  width : Fits c.width (logX k (j+1) - logX k j)
  fadeStep : Fits c.fadeStep (Real.exp (-(logX k (j+1)-logX k j)/2))
  radius : Fits c.radius (Real.sqrt (bx k j))⁻¹
  price : Fits c.price (piX k j)
  g : Fits c.g (gX k j)
  jump : Fits c.jump (UpperPrice.cellJump (gX k) j)

theorem makeCell_correct {k : Fin 310} {j : ℕ} (hk : k.val < 301)
    {l h v prev : B} (hl : Fits l (logX k j)) (hv : Fits v (logX k (j+1)))
    (hh : Fits h (logX k (j+1)-logX k j))
    (hprev : Fits prev (if j=0 then 0 else gX k (j-1))) :
    CellCorrect k j (makeCell l h v (UpperScale.base k).budget prev) := by
  have hn : bnc k j = ⌊((UpperScale.base k).budget : ℝ) / logX k (j+1)⌋₊ := by
    rw [bnc, rule_near k (by omega)]
    change ⌊_ / Real.log (cellPoint _ _ (bandCells k) _)⌋₊ = _
    rw [show logX k (j+1) = Real.log (cellPoint _ _ (bandN k) (j+1)) from rfl, bandN_near k (by omega)]
    rfl
  have hnBox : Fits (floor (div (pt (UpperScale.base k).budget) v)) (bnc k j : ℝ) := by
    rw [hn]
    apply fits_floor
    exact fits_quotient (by simpa only [Rat.cast_natCast] using fits_point ((UpperScale.base k).budget : ℚ)) hv
  have hconst : Fits (pt (2*aQ)) (2*decay) := by
    convert fits_point (2*aQ) using 1; norm_num [decay,aQ]
  have hpi := fits_exp (fits_times (fits_times hconst hnBox) hv)
  have hg := fits_quotient hpi hnBox
  have hrad := fits_exp (fits_times (fits_point (-1/2)) hl)
  have heq : Real.exp (((-1/2 : ℚ) : ℝ) * logX k j) = (Real.sqrt (bx k j))⁻¹ := by
    have hp : 0 < bx k j := zero_lt_one.trans (one_lt_bx k j)
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp, ← Real.exp_neg]
    congr 1
    norm_num
    ring
  rw [heq] at hrad
  have hstep := fits_exp (fits_times (fits_point (-1/2)) hh)
  have hs : (((-1/2:ℚ):ℝ) * (logX k (j+1)-logX k j)) = -(logX k (j+1)-logX k j)/2 := by
    norm_num
    ring
  rw [hs] at hstep
  exact ⟨hl,hv,hh,hstep,hrad,hpi,hg,fits_positivePart (fits_minus hg hprev)⟩

theorem charge_correct {k : Fin 310} {j d : ℕ} {c : Cell} (hc : CellCorrect k j c) (hd : 2 ≤ d)
    {e : B} (he : Fits e (errK k)) : Fits (charge d c e) (UpperPrice.chordCell decay d k j) := by
  let α := (d:ℝ)/2-1
  let H := logX k (j+1) - logX k j
  have ha : Fits (pt ((d:ℚ)/2-1)) α := by
    simpa [α] using fits_point ((d:ℚ)/2-1)
  have hz := fits_times ha hc.width
  have hf := fits_power hc.fadeStep (d-2)
  have heq : (Real.exp (-(logX k (j+1) - logX k j)/2))^(d-2) =
      Real.exp (-(α*(logX k (j+1)-logX k j))) := by
    rw [← Real.exp_nat_mul, Nat.cast_sub hd]
    congr 1
    unfold α
    push_cast
    ring
  rw [heq] at hf
  have h1 : Fits (pt 1) (1:ℝ) := by simpa using fits_point 1
  have h2 : Fits (pt 2) (2:ℝ) := by simpa using fits_point 2
  have hhalf : Fits (pt (1/2)) (1/2:ℝ) := by simpa using fits_point (1/2)
  have hfraction := fits_quotient (fits_minus h1 (fits_times (fits_plus h1 hz) hf)) hz
  have hleft := fits_quotient (fits_minus (fits_minus h1 hf) hfraction) ha
  have hright := fits_quotient hfraction ha
  have hrestart := fits_times (fits_times hc.price hc.radius) hc.radius
  have hchord := fits_plus (fits_times hleft (fits_inv hc.left)) (fits_times hright (fits_inv hc.right))
  have hmain := fits_times (fits_times (fits_plus hhalf he) hc.g) hchord
  have hb := fits_times (fits_times (fits_times h2 he) hc.jump) (fits_inv hc.left)
  simpa only [charge, UpperPrice.chordCell, UpperPrice.chordLeft, UpperPrice.chordRight,
    UpperPrice.chordFraction, one_div, α] using
    fits_times (fits_power hc.radius (d-2)) (fits_plus (fits_plus hrestart hmain) hb)

theorem band_sound {k : Fin 310} (hk : k.val < 301) (ok : bandOK k = true)
    {d : ℕ} (hd : d ∈ Finset.Icc 3 7) :
    ∑ j ∈ range (bandN k), UpperPrice.chordCell decay d k j ≤ (UpperPrice.chargeQ k d : ℝ) := by
  simp only [bandOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at ok
  obtain ⟨⟨⟨hx,hy⟩,h52⟩,hfinal⟩ := ok
  have hn : bandN k = 2 := by
    rw [bandN_near k (by omega), bandCells, ite_eq_left h52]
  have hlog (j : ℕ) : logX k j = Real.log (bandOf k).1 + (j:ℝ) *
      ((Real.log (bandOf k).2 - Real.log (bandOf k).1) / 2) := by
    simpa only [logX,hn,Nat.cast_ofNat] using UpperPrice.log_bx k j
  have hx0 : 0 < (bandOf k).1 := by
    exact_mod_cast (show (0:ℝ) < (bandOf k).1 by linarith [bandX_pos k])
  have hy0 : 0 < (bandOf k).2 := by exact_mod_cast (show (0:ℝ) < (bandOf k).2 from
      (show (0:ℝ) < (bandOf k).1 by exact_mod_cast hx0).trans (bandXY k))
  let l := bound (logBracket k.val).lo (logBracket k.val).hi
  let u := bound (logBracket (k.val+1)).lo (logBracket (k.val+1)).hi
  let h := mul (pt (1/2)) (sub u l)
  let v := add l h
  let c := makeCell l h v (UpperScale.base k).budget (pt 0)
  have hl := fits_log hx0 hx
  have hu := fits_log hy0 hy
  have hh := fits_times (fits_point (1/2)) (fits_minus hu hl)
  have hw (j : ℕ) : Fits h (logX k (j+1) - logX k j) := by
    convert hh using 1
    rw [hlog, hlog]
    push_cast
    ring
  have left0 : Fits l (logX k 0) := by simpa [hlog] using hl
  have mid : Fits v (logX k 1) := by
    convert fits_plus left0 (hw 0) using 1
    ring
  have right1 : Fits u (logX k 2) := by
    convert hu using 1
    rw [hlog]
    push_cast
    ring
  have prev0 : Fits (pt 0) (if (0:ℕ)=0 then (0:ℝ) else gX k (0-1)) := by simpa only [ite_true, Nat.cast_zero, Rat.cast_zero] using fits_point 0
  have c₀ := makeCell_correct hk left0 mid (hw 0) prev0
  have c₁ := makeCell_correct (j := 1) hk mid right1 (hw 1) (by simpa [c] using c₀.g : Fits c.g _)
  have he : Fits (div (pt (2411/5000000)) l) (errK k) := by
    convert fits_quotient (fits_point (2411/5000000)) left0 using 1
    unfold errK
    norm_num [logX]
    ring
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hd
  have hsum := fits_plus (charge_correct (d := d) c₀ (by omega) he) (charge_correct (d := d) c₁ (by omega) he)
  have hf := hfinal (d-3) (by omega)
  rw [show d-3+3 = d by omega] at hf
  simpa [hn, Finset.sum_range_succ] using of_below (a := bandChargeQ k d) hsum hf

end Sarkozy.RecordInduction.ChargeIntervals.Fixed
