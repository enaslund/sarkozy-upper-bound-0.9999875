module

public import Sarkozy.PaperNumbers.Histogram
public import Sarkozy.PaperNumbers.Checks
public import Mathlib.Algebra.Order.Floor.Div

/-! Integer weights and a deterministic count-bin lookup for replaying the
histogram of the actual greedy prime blocks. -/

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay

open Finset Sarkozy.PartV Sarkozy.PartVLaws

/-- The paper rounds each block weight upward after forming the integer
denominator. Natural ceiling division also handles a zero denominator. -/
def weight (d b : ℕ) : ℕ :=
  if d = 2 then (2^95 : ℕ) ⌈/⌉ b
  else if d = 3 then (2^127 : ℕ) ⌈/⌉ (b * Nat.sqrt (2^64*b))
  else (2^95 : ℕ) ⌈/⌉ (b^2)

theorem ceil_quotient (a b : ℕ) : ⌈(a:ℝ)/b⌉₊ = a ⌈/⌉ b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  apply le_antisymm
  · rw [Nat.ceil_le, div_le_iff₀ hb', mul_comm]
    exact_mod_cast (ceilDiv_le_iff_le_mul hb).mp (le_rfl : a ⌈/⌉ b ≤ _)
  · rw [ceilDiv_le_iff_le_mul hb]
    have h := (div_le_iff₀ hb').mp (Nat.le_ceil ((a:ℝ)/b))
    rw [mul_comm] at h
    exact_mod_cast h

theorem wd_eq (d b : ℕ) : Misc.wd d b = weight d b := by
  unfold Misc.wd weight Misc.w2 Misc.w3 Misc.w4
  have h95 : (((2^95:ℕ):ℝ)) = (2:ℝ)^95 := by norm_num
  have h127 : (((2^127:ℕ):ℝ)) = (2:ℝ)^127 := by norm_num
  split_ifs
  · rw [← ceil_quotient, h95]
  · rw [← ceil_quotient, h127, Nat.cast_mul]
  · rw [← ceil_quotient, h95, Nat.cast_pow]

/-- The recorded histogram bound written using integer square roots and
integer divisions on the heads of the original greedy blocks. -/
def IntegerHistogram : Prop :=
  ∀ k < 35, ∀ d : ℕ, (d = 2 ∨ d = 3) → ∀ t ∈ Icc 1 (2^16),
    (((greedyOf k).filter fun B => blockBin binU B = t).map fun B => weight d (B.headD 0)).sum ≤
      histAt k d t

theorem histogram_iff : HistogramClaim ↔ IntegerHistogram := by
  simp only [HistogramClaim, IntegerHistogram, wd_eq]

/-- The count-bin endpoints in random-access order. -/
def endpoints : Array ℕ := binEnds.toArray

def bisect (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel+1, lo, hi =>
    if lo+1 < hi then
      let m := (lo+hi)/2
      if p < endpoints[m]?.getD 0 then bisect p fuel lo m else bisect p fuel m hi
    else lo

/-- The index of the count bin containing p, with the final row supplying
the endpoint XCh when p is out of range. Thirteen bisections cover 5,668 rows. -/
def upperIndex (p : ℕ) : ℕ :=
  if 2^24 ≤ p ∧ p < XCh then bisect p 13 0 5668 else 5667

private theorem bisect_spec (p fuel lo hi : ℕ) (hlt : lo < hi) (hspan : hi-lo ≤ 2^fuel)
    (hl : binE lo ≤ p) (hh : p < binE hi) :
    let i := bisect p fuel lo hi
    lo ≤ i ∧ i < hi ∧ binE i ≤ p ∧ p < binE (i+1) := by
  induction fuel generalizing lo hi with
  | zero =>
    have he : hi = lo+1 := by simp only [pow_zero] at hspan; omega
    exact ⟨le_rfl,hlt,hl,he ▸ hh⟩
  | succ n ih =>
    rw [pow_succ] at hspan
    dsimp only [bisect]
    split_ifs with hw hm
    · have hs := ih lo ((lo+hi)/2) (by omega) (by omega) hl
        (show p < binE ((lo+hi)/2) by
          simpa only [endpoints,List.getElem?_toArray,binE,List.getD_eq_getElem?_getD] using hm)
      exact ⟨hs.1,hs.2.1.trans_le (by omega),hs.2.2⟩
    · have hs := ih ((lo+hi)/2) hi (by omega) (by omega)
        (show binE ((lo+hi)/2) ≤ p by
          simpa only [endpoints,List.getElem?_toArray,binE,List.getD_eq_getElem?_getD,not_lt] using hm) hh
      exact ⟨le_trans (by omega) hs.1,hs.2⟩
    · have he : hi = lo+1 := by omega
      exact ⟨le_rfl,hlt,hl,he ▸ hh⟩

private theorem pairwise_of_chain : ∀ xs : List ℕ,
    StrictlyIncreasing xs = true → xs.Pairwise (· < ·)
  | [], _ => by simp
  | [_], _ => by simp
  | x::y::xs, h => by
      have h' : x < y ∧ StrictlyIncreasing (y::xs) = true := by
        simpa only [StrictlyIncreasing, Bool.and_eq_true, decide_eq_true_eq] using h
      exact List.pairwise_cons_cons_iff_of_trans.mpr ⟨h'.1, pairwise_of_chain (y::xs) h'.2⟩

private theorem endpoint (i : ℕ) (hi : i < binEnds.length) : binEnds[i] = binE i :=
  (List.getD_eq_getElem _ _ hi).symm

private theorem first_above (p i : ℕ) (hi : i < 5668) (hlow : binE i ≤ p)
    (hhigh : p < binE (i+1)) : binEnds.findIdx (fun n => p < n) = i+1 := by
  have hi' : i < binEnds.length := by rw [binEnds_length]; omega
  have his : i+1 < binEnds.length := by rw [binEnds_length]; omega
  have hs := pairwise_of_chain _ binEnds_chain
  apply (List.findIdx_eq his).mpr
  refine ⟨?_, ?_⟩
  · rw [endpoint _ his]
    exact decide_eq_true hhigh
  · intro j hj
    have hlt : j < binEnds.length := hj.trans his
    have hle : binEnds[j] ≤ binEnds[i] := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hji | rfl
      · exact (List.pairwise_iff_getElem.mp hs j i hlt hi' hji).le
      · exact le_rfl
    rw [endpoint i hi'] at hle
    exact decide_eq_false (not_lt.mpr (hle.trans hlow))

/-- A certified interval can supply the same row directly. -/
theorem upperIndex_of_interval {p i : ℕ} (h : 2^24 ≤ p ∧ p < XCh)
    (hi : i < 5668) (hlow : binE i ≤ p) (hhigh : p < binE (i+1)) : upperIndex p = i := by
  rw [upperIndex, ite_eq_left h]
  have hs := bisect_spec p 13 0 5668 (by decide) (by decide) (binE_zero ▸ h.1) (binE_last ▸ h.2)
  have hb := first_above p _ hs.2.1 hs.2.2.1 hs.2.2.2
  rw [first_above p i hi hlow hhigh] at hb
  exact (Nat.succ.inj hb).symm

theorem upperIndex_lt (p : ℕ) : upperIndex p < 5668 := by
  by_cases h : 2^24 ≤ p ∧ p < XCh
  · obtain ⟨i,hi,hl,hh⟩ := exists_bin h.1 h.2
    rw [upperIndex_of_interval h hi hl hh]
    exact hi
  · rw [upperIndex, ite_eq_right h]
    decide

theorem binHi_eq_upperIndex (p : ℕ) : binHi p = binE (upperIndex p + 1) := by
  unfold binHi
  split_ifs with h
  · have hs := (exists_bin h.1 h.2).choose_spec
    rw [upperIndex_of_interval h hs.1 hs.2.1 hs.2.2]
  · rw [upperIndex, ite_eq_right h]
    exact binE_last.symm

def upperBin (p : ℕ) : ℕ := binE (upperIndex p + 1)

theorem upperBin_eq (p : ℕ) : upperBin p = binHi p := (binHi_eq_upperIndex p).symm

end Sarkozy.PaperNumbers.HistogramReplay
