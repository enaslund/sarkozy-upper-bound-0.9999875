module

public import Supplement.SelectedHistogramBitSieve

/-! The residue, period and coverage checks for an odd sieve divisor follow
from modular arithmetic. Consequently each bin only needs one mask equality. -/

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.BitSieve

theorem paramOK_of_odd (s n d : ℕ) (hd : 2 < d) (hodd : d%2=1) :
    paramOK s n d = true := by
  let inv := if d%4=3 then (d+1)/4 else (3*d+1)/4
  have hd4 : d%4 = 1 ∨ d%4 = 3 := by omega
  have h4 : 4*inv = d+1 ∨ 4*inv = 3*d+1 := by
    dsimp [inv]
    split <;> omega
  have hinv : (4*inv) ≡ 1 [MOD d] := by
    rcases h4 with h | h
    · rw [h]; simpa only [Nat.mul_one] using (Nat.ModEq.modulus_mul_add (m := d) (a := 1) (b := 1))
    · rw [h,Nat.mul_comm 3 d]; exact Nat.ModEq.modulus_mul_add
  have hdl : s % d < d := Nat.mod_lt s (by omega)
  unfold paramOK
  apply decide_eq_true
  refine ⟨Nat.mod_lt _ (by omega),?_,?_,?_⟩
  · apply Nat.modEq_zero_iff_dvd.mp
    calc
      s+4*offset s d ≡ s%d+4*((d-s%d)*inv) [MOD d] :=
        (Nat.mod_modEq s d).symm.add ((Nat.mod_modEq _ d).mul_left 4)
      _ = s%d+(d-s%d)*(4*inv) := by ring
      _ ≡ s%d+(d-s%d)*1 [MOD d] := (hinv.mul_left _).add_left _
      _ = d := by rw [Nat.mul_one]; omega
      _ ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl d)
  · rw [Nat.Coprime,Nat.gcd_comm d 4,Nat.gcd_rec 4 d]
    rcases hd4 with h | h <;> rw [h] <;> decide
  · have hdiv := Nat.div_add_mod n d
    have hrem := Nat.mod_lt n (show 0<d by omega)
    calc
      n ≤ d*(n/d+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
      _ ≤ d*2^(depth d n) := Nat.mul_le_mul_left _ Nat.lt_log2_self.le


private theorem odd_divisor {d m : ℕ} (h : d ∈ divisors m) : 2 < d ∧ d%2=1 := by
  obtain ⟨hr,hf⟩ := List.mem_filter.mp h
  obtain ⟨hl,_⟩ := List.mem_range'_1.mp hr
  have h2 : ¬2 ∣ d := by
    intro he
    by_cases hs : d ≤ 263
    · have hp : d.Prime := of_decide_eq_true (by simpa only [ite_eq_left hs] using hf)
      rcases (Nat.dvd_prime hp).mp he with h | h <;> omega
    · have hc : d.Coprime (Nat.factorialBinarySplitting 263) :=
        of_decide_eq_true (by simpa only [ite_eq_right hs] using hf)
      have hd : 2 ∣ Nat.factorialBinarySplitting 263 := by
        rw [← Nat.factorial_eq_factorialBinarySplitting]
        exact Nat.dvd_factorial (by decide) (by decide)
      have := Nat.dvd_gcd he hd
      rw [show d.gcd (Nat.factorialBinarySplitting 263) = 1 from hc] at this
      omega
  omega

def maskMatches (ds : List ℕ) (L : PrimeLayout) (j : ℕ) : Bool :=
  let n := Masks.span (L.rows j)
  pack (L.rows j) == ((2^n-1) ^^^ ((marked (L.start j) n ds) % 2^n))

theorem checkedRange_of_masks {L : PrimeLayout} {start count : ℕ} (ds : List ℕ)
    (he : ds = divisors L.cutoff) (aligned : ∀ j < L.numBins, L.Aligned j)
    (fits : start+count ≤ L.numBins)
    (h : ∀ i : Fin count, maskMatches ds L (start+i) = true) : L.CheckedRange start count := by
  apply checkedRange_of_list ds he aligned fits
  intro i
  apply Bool.and_eq_true_iff.mpr
  refine ⟨List.all_eq_true.mpr (fun d hd => ?_),h i⟩
  obtain ⟨hlo,hod⟩ := odd_divisor (he ▸ hd)
  exact paramOK_of_odd _ _ _ hlo hod

end Sarkozy.PaperNumbers.HistogramReplay.BitSieve
