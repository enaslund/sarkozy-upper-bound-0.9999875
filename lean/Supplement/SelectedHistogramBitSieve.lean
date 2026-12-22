module

public import Supplement.SelectedHistogramPrimeLayout

/-! A packed Eratosthenes sieve for a residue-three count bin. Each odd divisor
marks an arithmetic progression of bit positions. The certificate compares the
union of those progressions against the entire recorded mask. -/

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.BitSieve

def tile (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | l+1 => let v := tile d l; v ||| (v <<< (d*2^l))

private theorem tile_spec (d : ℕ) (hd : 0 < d) (l i : ℕ) :
    (tile d l).testBit i = true ↔ i < d * 2^l ∧ d ∣ i := by
  induction l generalizing i with
  | zero =>
    rw [tile,show (1:ℕ) = 2^0 by decide,Nat.testBit_two_pow]
    simp only [decide_eq_true_eq,pow_zero,Nat.mul_one]
    constructor
    · rintro rfl; exact ⟨hd,dvd_zero _⟩
    · rintro ⟨hlt,hdiv⟩
      by_contra hne
      have := Nat.le_of_dvd (show 0 < i by omega) hdiv
      omega
  | succ l ih =>
    let w := d*2^l
    have hw : d ∣ w := dvd_mul_right _ _
    rw [tile,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,ih,ih,show d*2^(l+1) = w+w by simp [w,pow_succ,Nat.mul_two,Nat.mul_add]]
    change (i < w ∧ d ∣ i) ∨ (i ≥ w ∧ i-w < w ∧ d ∣ i-w) ↔ _
    constructor
    · rintro (⟨hi,hdv⟩ | ⟨hi,hj,hv⟩)
      · exact ⟨by omega,hdv⟩
      · exact ⟨by omega,by simpa only [Nat.sub_add_cancel hi] using dvd_add hv hw⟩
    · rintro ⟨hi,hdv⟩
      rcases lt_or_ge i w with h | h
      · exact Or.inl ⟨h,hdv⟩
      · exact Or.inr ⟨h,by omega,Nat.dvd_sub hdv hw⟩

def offset (s d : ℕ) : ℕ :=
  (d - s%d) * (if d%4 = 3 then (d+1)/4 else (3*d+1)/4) % d

def depth (d n : ℕ) : ℕ := (n/d+1).log2+1

def marks (s n d : ℕ) : ℕ := tile d (depth d n) <<< offset s d

def paramOK (s n d : ℕ) : Bool :=
  decide (offset s d < d ∧ d ∣ s+4*offset s d ∧ d.Coprime 4 ∧ n ≤ d*2^(depth d n))

private theorem marks_spec (s n d i : ℕ) (hi : i < n) (hok : paramOK s n d = true) :
    (marks s n d).testBit i = true ↔ d ∣ s+4*i := by
  obtain ⟨ho,hd,hc,hn⟩ := of_decide_eq_true hok
  have diff (a b : ℕ) (ha : d ∣ s+4*a) (hb : d ∣ s+4*b) : d ∣ b-a := by
    have h := Nat.dvd_sub hb ha
    rw [show (s+4*b)-(s+4*a) = 4*(b-a) by omega] at h
    exact hc.dvd_of_dvd_mul_left h
  simp only [marks,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,tile_spec d (show 0 < d by omega) (depth d n) (i-offset s d)]
  constructor
  · rintro ⟨hle,_,hdiv⟩
    have := dvd_add hd (dvd_mul_of_dvd_right hdiv 4)
    rwa [show s+4*offset s d+4*(i-offset s d)=s+4*i by omega] at this
  · intro hp
    have hlo : offset s d ≤ i := by
      by_contra h
      have := Nat.le_of_dvd (show 0 < offset s d-i by omega) (diff i _ hp hd)
      omega
    exact ⟨hlo,by omega,diff _ i hd hp⟩

/-- All odd primes up to the cutoff pass this inexpensive filter. Extra divisors
would also be sound provided they lie strictly between one and the candidates. -/
def divisors (m : ℕ) : List ℕ :=
  (List.range' 3 (m-2)).filter fun d =>
    if d ≤ 263 then decide d.Prime else decide (d.Coprime (Nat.factorialBinarySplitting 263))

private theorem divisors_iff (s m : ℕ) (ho : s%2 = 1) (hs : 2 ≤ s) (hm : m < s)
    (hl : s.sqrt ≤ m) : ¬s.Prime ↔ ∃ d ∈ divisors m, d ∣ s := by
  simp only [divisors,List.mem_filter,List.mem_range'_1]
  constructor
  · intro hn
    have hprime := Nat.minFac_prime (by omega : s ≠ 1)
    have hdvd := Nat.minFac_dvd s
    have hsmall := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega : 0 < s) hn)
    have hd2 := hprime.two_le
    have hd3 : 3 ≤ s.minFac := by
      by_contra h
      have h2 : s.minFac = 2 := by omega
      rw [h2] at hdvd
      omega
    refine ⟨s.minFac,⟨⟨hd3,by omega⟩,?_⟩,hdvd⟩
    split
    · exact decide_eq_true hprime
    · rename_i h
      rw [← Nat.factorial_eq_factorialBinarySplitting]
      exact decide_eq_true (hprime.coprime_factorial_of_lt (by omega))
  · rintro ⟨d,⟨⟨hd,hmax⟩,_⟩,hdvd⟩ hp
    rcases (Nat.dvd_prime hp).mp hdvd with h | h <;> omega

def marked (s n : ℕ) (ds : List ℕ) : ℕ :=
  ds.foldl (fun acc d => acc ||| marks s n d) 0

private theorem marked_spec (s n i : ℕ) (hi : i < n) (ds : List ℕ)
    (good : ds.all (paramOK s n) = true) :
    (marked s n ds).testBit i = true ↔ ∃ d ∈ ds, d ∣ s+4*i := by
  have aux (ds : List ℕ) (acc : ℕ) (ok : ds.all (paramOK s n) = true) :
      (ds.foldl (fun (acc d : ℕ) => acc ||| marks s n d) acc).testBit i = true ↔
      acc.testBit i = true ∨ ∃ d ∈ ds, d ∣ s+4*i := by
    induction ds generalizing acc with
    | nil => simp
    | cons d ds ih =>
      obtain ⟨hd,ht⟩ := Bool.and_eq_true_iff.mp ok
      rw [List.foldl_cons,ih _ ht,Nat.testBit_or,Bool.or_eq_true,marks_spec _ _ _ _ hi hd]
      simp only [List.mem_cons,exists_eq_or_imp,or_assoc]
  simpa only [marked,Nat.zero_testBit,Bool.false_eq_true,false_or] using aux ds 0 good

/-- Consecutive little-endian row masks, truncated to the recorded row widths. -/
def pack : List Masks.Row → ℕ
  | [] => 0
  | (w,b) :: rows => (b % 2^w) ||| ((pack rows) <<< w)

private theorem check_of_pack (s factor : ℕ) (rows : List Masks.Row)
    (h : ∀ i < Masks.span rows, (pack rows).testBit i = decide ((s+4*i).Coprime factor)) :
    Masks.check s factor rows = true := by
  induction rows generalizing s with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨w,b⟩ := row
    have hspan : Masks.span ((w,b)::rows) = w + Masks.span rows := rfl
    rw [Masks.check,Bool.and_eq_true]
    constructor
    · apply List.all_eq_true.mpr
      intro i hi
      have hl := List.mem_range.mp hi
      have hle : ¬w ≤ i := by omega
      have ht := h i (hspan ▸ (by omega))
      apply beq_iff_eq.mpr
      simpa only [pack,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,
        decide_eq_true hl,decide_eq_false hle,Bool.true_and,Bool.false_and,Bool.or_false] using ht
    · apply ih
      intro i hi
      have ht := h (w+i) (hspan ▸ (by omega))
      have hle : w ≤ w+i := by omega
      have hlt : ¬ w+i<w := by omega
      simpa only [pack,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,
        decide_eq_false hlt,decide_eq_true hle,Bool.false_and,Bool.true_and,Bool.false_or,
        Nat.add_sub_cancel_left,show s+4*(w+i) = s+4*w+4*i by omega] using ht

def verifiedWith (ds : List ℕ) (L : PrimeLayout) (j : ℕ) : Bool :=
  let s := L.start j
  let n := Masks.span (L.rows j)
  ds.all (paramOK s n) && (pack (L.rows j) == ((2^n-1) ^^^ ((marked s n ds) % 2^n)))

def verified (L : PrimeLayout) (j : ℕ) : Bool := verifiedWith (divisors L.cutoff) L j

theorem checked_of_verified {L : PrimeLayout} {j : ℕ} (ha : L.Aligned j)
    (hv : verified L j = true) : L.checked j = true := by
  obtain ⟨hend,hlo,hcut,_,hsqrt,_,_⟩ := ha
  obtain ⟨hparam,hpack⟩ := Bool.and_eq_true_iff.mp hv
  apply check_of_pack
  intro i hi
  rw [beq_iff_eq.mp hpack,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
    Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  have hodd : (L.start j+4*i)%2 = 1 := by unfold PrimeLayout.start; omega
  have hs : (L.start j+4*i).sqrt ≤ L.cutoff := by
    apply (Nat.sqrt_le_sqrt _).trans hsqrt
    omega
  have hp := (marked_spec _ _ _ hi _ hparam).trans
    (divisors_iff _ _ hodd (by omega) (by omega) hs).symm
  have hc := Prefix.prime_iff_coprime (p := L.start j+4*i) (m := L.cutoff) (by omega) hs (by omega)
  cases he : (marked (L.start j) (Masks.span (L.rows j)) (divisors L.cutoff)).testBit i <;>
    simp_all [Nat.Coprime]

def VerifiedRange (L : PrimeLayout) (start count : ℕ) : Prop :=
  ∀ i : Fin count, verified L (start+i) = true

instance (L : PrimeLayout) (start count : ℕ) : Decidable (VerifiedRange L start count) := by
  unfold VerifiedRange
  infer_instance

theorem checkedRange_of_verified {L : PrimeLayout} {start count : ℕ}
    (aligned : ∀ j < L.numBins, L.Aligned j) (fits : start+count ≤ L.numBins)
    (h : VerifiedRange L start count) : L.CheckedRange start count := by
  intro i
  apply checked_of_verified (aligned _ (by have := i.isLt; omega))
  exact h i

/-- Check the divisor list only once per physical part, then reuse that literal
list in every bin's kernel reduction. -/
theorem checkedRange_of_list {L : PrimeLayout} {start count : ℕ} (ds : List ℕ)
    (he : ds = divisors L.cutoff) (aligned : ∀ j < L.numBins, L.Aligned j)
    (fits : start+count ≤ L.numBins)
    (h : ∀ i : Fin count, verifiedWith ds L (start+i) = true) : L.CheckedRange start count := by
  subst ds
  exact checkedRange_of_verified aligned fits h

end Sarkozy.PaperNumbers.HistogramReplay.BitSieve
