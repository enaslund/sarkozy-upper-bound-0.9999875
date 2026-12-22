module

public import Supplement.SelectedHistogramCheck

/-! Segmented Eratosthenes on the progression of possible prime labels. -/

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.Sieve


def mark (base : ℕ) (a : Array Bool) (m : ℕ) : Array Bool :=
  if m % 4 = 3 ∧ base ≤ m/4 then a.setIfInBounds (m/4-base) true else a

def multiples (base n d : ℕ) : List ℕ :=
  let lo := (4*base+3)/d
  let stop := (4*(base+n)+3)/d+1
  (List.range' lo (stop-lo)).map (d*·)

def markDivisor (base n : ℕ) (a : Array Bool) (d : ℕ) : Array Bool :=
  (multiples base n d).foldl (mark base) a

def smallPrimes (t : ℕ) : List ℕ := (List.range (t+1)).filter fun d => d.Prime

def flags (base n : ℕ) : Array Bool :=
  (smallPrimes (4*(base+n)+3).sqrt).foldl (markDivisor base n) (Array.replicate n false)

def segment (base n : ℕ) : List ℕ :=
  let a := flags base n
  (List.range' (4*base+3) n 4).filter fun q => !(a[q/4-base]?.getD false)

private theorem fold_size {α : Type} (xs : List α) (f : Array Bool → α → Array Bool)
    (hs : ∀ a x, (f a x).size = a.size) (a : Array Bool) : (xs.foldl f a).size = a.size := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons,ih,hs]

private theorem fold_hits {α : Type} (xs : List α) (f : Array Bool → α → Array Bool)
    (P : α → Prop) (i : ℕ) (hs : ∀ a x, (f a x).size = a.size)
    (hf : ∀ a x, i < a.size →
      ((f a x)[i]?.getD false = true ↔ a[i]?.getD false = true ∨ P x))
    (a : Array Bool) (hi : i < a.size) :
    (xs.foldl f a)[i]?.getD false = true ↔ a[i]?.getD false = true ∨ ∃ x ∈ xs, P x := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih _ (hs a x ▸ hi), hf _ _ hi]
    simp only [List.mem_cons,exists_eq_or_imp]
    tauto

private theorem mark_size (base : ℕ) (a : Array Bool) (m : ℕ) : (mark base a m).size = a.size := by
  unfold mark
  split <;> simp

private theorem mark_hit (base i : ℕ) (a : Array Bool) (m : ℕ) (hi : i < a.size) :
    (mark base a m)[i]?.getD false = true ↔ a[i]?.getD false = true ∨ m = 4*(base+i)+3 := by
  have hm : m = 4*(base+i)+3 ↔ (m%4=3 ∧ base ≤ m/4) ∧ m/4-base=i := by omega
  rw [hm]
  by_cases h : m%4=3 ∧ base ≤ m/4
  · rw [mark,ite_eq_left h,Array.getElem?_setIfInBounds]
    by_cases he : m/4-base=i <;> simp [he,h,hi]
  · simp [mark,h]

private theorem mem_multiples (base n d i : ℕ) (hi : i < n) :
    4*(base+i)+3 ∈ multiples base n d ↔ d ∣ 4*(base+i)+3 := by
  simp only [multiples,List.mem_map,List.mem_range'_1]
  constructor
  · rintro ⟨t,_,ht⟩
    exact ⟨t,ht.symm⟩
  · rintro ⟨t,ht⟩
    have hd : 0 < d := by
      cases d with
      | zero => simp at ht
      | succ z => exact Nat.zero_lt_succ z
    have ht' : (4*(base+i)+3)/d = t := by rw [ht,Nat.mul_div_cancel_left _ hd]
    have h1 : (4*base+3)/d ≤ (4*(base+i)+3)/d := Nat.div_le_div_right (show 4*base+3 ≤ 4*(base+i)+3 by omega)
    have h2 : (4*(base+i)+3)/d ≤ (4*(base+n)+3)/d := Nat.div_le_div_right (show 4*(base+i)+3 ≤ 4*(base+n)+3 by omega)
    exact ⟨t,⟨by omega,by omega⟩,ht.symm⟩

private theorem divisor_size (base n : ℕ) (a : Array Bool) (d : ℕ) :
    (markDivisor base n a d).size = a.size := fold_size _ _ (mark_size base) _

private theorem divisor_hit (base n i : ℕ) (hin : i < n) (a : Array Bool) (d : ℕ) (hi : i < a.size) :
    (markDivisor base n a d)[i]?.getD false = true ↔ a[i]?.getD false = true ∨ d ∣ 4*(base+i)+3 := by
  rw [markDivisor, fold_hits _ _ _ i (mark_size base) (mark_hit base i) a hi]
  have he : (∃ x ∈ multiples base n d, x = 4*(base+i)+3) ↔ 4*(base+i)+3 ∈ multiples base n d := by simp
  exact or_congr Iff.rfl (he.trans (mem_multiples base n d i hin))

private theorem composite_iff (q t : ℕ) (h2 : 2 ≤ q) (hl : q.sqrt ≤ t) (hh : t < q) :
    ¬q.Prime ↔ ∃ d ∈ smallPrimes t, d ∣ q := by
  simp only [smallPrimes,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · intro h
    have hn : ¬∀ m, 2 ≤ m → m ≤ q.sqrt → ¬m ∣ q := fun hp => h (Nat.prime_def_le_sqrt.mpr ⟨h2,hp⟩)
    push Not at hn
    obtain ⟨m,hm,hms,hmq⟩ := hn
    obtain ⟨d,hd,hdm⟩ := Nat.exists_prime_and_dvd (show m≠1 by omega)
    exact ⟨d,⟨by have := Nat.le_of_dvd (by omega : 0 < m) hdm; omega,hd⟩,hdm.trans hmq⟩
  · rintro ⟨d,⟨hdt,hd⟩,hdq⟩ hp
    rcases (Nat.dvd_prime hp).mp hdq with h | h
    · exact hd.ne_one h
    · omega

theorem flags_spec (base n i : ℕ) (hi : i < n) (hfar : (4*(base+n)+3).sqrt < 4*base+3) :
    (flags base n)[i]?.getD false = true ↔ ¬(4*(base+i)+3).Prime := by
  rw [flags, fold_hits _ _ _ i (divisor_size base n) (divisor_hit base n i hi) _
      (by simpa using hi),Array.getElem?_replicate,ite_eq_left hi]
  simp only [Option.getD_some,Bool.false_eq_true,false_or]
  exact (composite_iff _ _ (by omega) (Nat.sqrt_le_sqrt (by omega)) (by omega)).symm

/-- The unmarked residue-three labels in a segment are exactly its primes. -/
theorem segment_eq (base n : ℕ) (hfar : (4*(base+n)+3).sqrt < 4*base+3) :
    segment base n = (List.range' (4*base+3) n 4).filter fun q => q.Prime := by
  unfold segment
  apply List.filter_congr
  intro q hq
  obtain ⟨i,hi,rfl⟩ := List.mem_range'.mp hq
  have hx : (4*base+3+4*i)/4-base = i := by omega
  rw [hx,show 4*base+3+4*i = 4*(base+i)+3 by omega]
  have h := flags_spec base n i hi hfar
  cases he : (flags base n)[i]?.getD false <;> simp_all

/-- Adjacent sieve segments concatenate in increasing order. -/
theorem segment_append (base n m : ℕ) (hfar : (4*(base+(n+m))+3).sqrt < 4*base+3) :
    segment base (n+m) = segment base n ++ segment (base+n) m := by
  have h1 : (4*(base+n)+3).sqrt < 4*base+3 := (Nat.sqrt_le_sqrt (by omega)).trans_lt hfar
  have h2 : (4*((base+n)+m)+3).sqrt < 4*(base+n)+3 := by
    rw [Nat.add_assoc]
    exact hfar.trans_le (by omega)
  rw [segment_eq _ _ hfar,segment_eq _ _ h1,segment_eq _ _ h2,
    ← List.filter_append, show 4*(base+n)+3 = (4*base+3)+4*n by omega, List.range'_append]

/-- Each of the 35 actual prime parts can be recovered by the segmented sieve. -/
theorem primeList_eq_segment (k : ℕ) (hk : k < 35) :
    primeList k = segment (partE k/4) (partE (k+1)/4-partE k/4) := by
  have hs : ∀ j : Fin 35, (4*(partE j/4+(partE (j+1)/4-partE j/4))+3).sqrt < 4*(partE j/4)+3 := by
    decide +kernel
  exact (segment_eq _ _ (hs ⟨k,hk⟩)).symm

end Sarkozy.PaperNumbers.HistogramReplay.Sieve
