module

public import Supplement.UpperPriceChord
public import Sarkozy.HsumProof.NumBounds

/-!
# Upper charges on the recorded cells

The band bound from partial summation has a restart on every cell, the
integral main term and an initial or positive-jump boundary term. This
module collects all three terms on each cell using the factorization in
`certificates/root_caps/prices.py`.
-/

@[expose] public section

open Finset

namespace Sarkozy.RecordInduction.UpperPrice

open Sarkozy.PartV Sarkozy.PaperNumbers Sarkozy.NumericalFields Sarkozy.HsumProof Sarkozy.Misc

/-- Positive increment of `g`, with previous value zero at the first cell. -/
noncomputable def cellJump (g : ℕ → ℝ) (j : ℕ) : ℝ :=
  max 0 (g j - (if j = 0 then 0 else g (j-1)))

theorem cellEdge_eq_sum {n : ℕ} (hn : 1 ≤ n) (x g : ℕ → ℝ) (s : ℝ) (hg : 0 ≤ g 0) :
    cellEdge n x g s =
      ∑ j ∈ range n, 2 * cellJump g j * (x j ^ (1-s) / Real.log (x j)) := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < n)]
  simp only [cellEdge, cellJump, ↓reduceIte, sub_zero, max_eq_right hg]
  congr 1
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj0 : j ≠ 0 := by have := (mem_Ico.mp hj).1; omega
  simp only [hj0, ↓reduceIte]
  rw [max_comm]
  ring

/-- Formula accumulated in `charges` at degree `d` on the j-th recorded cell. -/
noncomputable def chordCell (a : ℝ) (d : ℕ) (k : Fin 310) (j : ℕ) : ℝ :=
  let x := bx k j
  let u := Real.log x
  let v := Real.log (bx k (j+1))
  let α := (d : ℝ)/2 - 1
  let r := (Real.sqrt x)⁻¹
  let g := cellG a (bx k) (bnc k)
  r ^ (d-2) * (cellPi a (bx k) (bnc k) j * r * r +
    ((1/2 + errK k) * g j) * (chordLeft α (v-u) * (1/u) + chordRight α (v-u) * (1/v)) +
    (2 * errK k * cellJump g j) * (1/u))

/-- The recorded geometric grid has strictly positive log widths. -/
theorem bx_lt_succ (k : Fin 310) (j : ℕ) : bx k j < bx k (j+1) := by
  have hx : (0 : ℝ) < (bandOf k).1 := by linarith [bandX_pos k]
  have hy := hx.trans (bandXY k)
  unfold bx
  rw [cellPoint_eq hx hy, cellPoint_eq hx hy]
  apply mul_lt_mul_of_pos_left _ hx
  apply Real.rpow_lt_rpow_of_exponent_lt
  · exact (one_lt_div hx).mpr (bandXY k)
  · have hn : (0 : ℝ) < bandN k := by exact_mod_cast (one_le_bandN k)
    push_cast
    exact div_lt_div_of_pos_right (by linarith) hn

/-- Bound the exact partial-summation expression by the chord charges on its
own cell grid, preserving the changes in `g` at each boundary. -/
theorem bandBound_le_chordCells (a : ℝ) {d : ℕ} (hd : 3 ≤ d) (k : Fin 310) :
    bandBound a d k ≤ ∑ j ∈ range (bandN k), chordCell a d k j := by
  let x := bx k
  let g := cellG a x (bnc k)
  let p := cellPi a x (bnc k)
  let s : ℝ := (d : ℝ) / 2
  let e := errK k
  have herr := errK_nonneg k
  have hmain : 0 ≤ 1/2 + e := by dsimp [e]; linarith
  have hs : 1 < s := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [s]
    linarith
  calc
    bandBound a d k = ∑ j ∈ range (bandN k), (p j * x j ^ (-s) +
        (1/2 + e) * (g j * cellIntegral s (x j) (x (j+1))) +
        e * (2 * cellJump g j * (x j ^ (1-s) / Real.log (x j)))) := by
      unfold bandBound
      rw [cellEdge_eq_sum (one_le_bandN k) _ _ _ (cellG_nonneg _ _ _ _)]
      simp only [sum_add_distrib, ← mul_sum]
      rfl
    _ ≤ _ := by
      refine sum_le_sum fun j _ => ?_
      have hx := one_lt_bx k j
      have hx₀ : 0 < x j := lt_trans zero_lt_one hx
      let r := (Real.sqrt (x j))⁻¹
      have hpow : x j ^ (1-s) = r ^ (d-2) := by
        rw [radiusPower hx₀ (by omega : 2 ≤ d), Real.rpow_def_of_pos hx₀]
        dsimp [s]
        congr 1
        ring
      have hrestart : x j ^ (-s) = r ^ (d-2) * r * r := by
        rw [← hpow, show -s = (1-s) + (-1 : ℝ) by ring, Real.rpow_add hx₀, Real.rpow_neg_one,
          mul_assoc]
        congr 1
        dsimp [r]
        rw [← mul_inv, Real.mul_self_sqrt hx₀.le]
      have hI := cellIntegral_le_price_chord hx (bx_lt_succ k j) hs
      rw [← radiusPower hx₀ (by omega : 2 ≤ d)] at hI
      have hbound := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hI (cellG_nonneg a x (bnc k) j)) hmain
      rw [hrestart, hpow]
      apply (add_le_add (add_le_add le_rfl hbound) le_rfl).trans_eq
      dsimp only [chordCell, p, e, g, x, s, r]
      ring

/-- The log coordinate of cell `j` agrees with the script's repeated additions
of one fixed step, including the initial and final band endpoints. -/
theorem log_bx (k : Fin 310) (j : ℕ) :
    Real.log (bx k j) = Real.log (bandOf k).1 + j *
      ((Real.log (bandOf k).2 - Real.log (bandOf k).1) / bandN k) := by
  have hx : (0 : ℝ) < (bandOf k).1 := by linarith [bandX_pos k]
  have hy := hx.trans (bandXY k)
  unfold bx
  rw [cellPoint_eq hx hy, Real.log_mul hx.ne' (Real.rpow_pos_of_pos (div_pos hy hx) _).ne',
    Real.log_rpow (div_pos hy hx), Real.log_div hy.ne' hx.ne']
  ring

/-- One log step is independent of the cell index. -/
theorem log_bx_step (k : Fin 310) (j : ℕ) :
    Real.log (bx k (j+1)) - Real.log (bx k j) =
      (Real.log (bandOf k).2 - Real.log (bandOf k).1) / bandN k := by
  rw [log_bx, log_bx]
  push_cast
  ring

/-- Within a run of constant cardinality the script updates the price by the
same exponential growth factor on every step. At a change of cardinality
`cellPi` always gives the freshly computed price. -/
theorem cellPi_step {k : Fin 310} {j : ℕ} (a : ℝ) (hn : bnc k (j+1) = bnc k j) :
    cellPi a (bx k) (bnc k) (j+1) = cellPi a (bx k) (bnc k) j *
      Real.exp (2 * a * bnc k j *
        ((Real.log (bandOf k).2 - Real.log (bandOf k).1) / bandN k)) := by
  unfold cellPi
  rw [hn, ← Real.exp_add, ← log_bx_step k (j+1)]
  congr 1
  ring

open Sarkozy.PartVLaws Sarkozy.MainTarget Sarkozy.BlockSpecPaper Sarkozy.UpperComparison

/-- From a numerical enclosure of the explicit real chord sums to the charges
on the selected paper blocks at the published exponent. Taking `U` to be the
per-band rational table is the hypothesis `UpperPrice.ChargeBounds` of the
direct price theorem. -/
theorem chargeBounds_of_chordCells (hB : Target.BMOR) {U : Fin 310 → ℕ → ℝ}
    (hU : ∀ k d, d ∈ upperDegrees → ∑ j ∈ range (bandN k), chordCell decay d k j ≤ U k d) :
    ∀ k d, d ∈ upperDegrees →
      ∑ b ∈ univ.filter (fun b : PaperBlock paperCell => blockSite b = .inr k),
        paperSelAt (paperAtomMap (paperBlockOf paperCell)) decay (.inr b) *
          BlockSpecPaper.blockScale b ^ d ≤ U k d := by
  intro k d hd
  have hcharge := bandCharge_le_bandBound hB k (by norm_num [decay] : 0 ≤ decay) d
  have h := hcharge.trans ((bandBound_le_chordCells decay (mem_Icc.mp hd).1 k).trans (hU k d hd))
  simpa only [mul_comm] using h

end Sarkozy.RecordInduction.UpperPrice
