module

public import Supplement.SelectedHistogramBitSieveOdd

/-! Check wide count bins in independently certified windows. Each divisor
marks only positions within one window. The complete set of window tests
implies the original full-width mask equality. -/
@[expose] public section
namespace Sarkozy.PaperNumbers.HistogramReplay.BitSieve

private theorem bit_period (d : ℕ) (hd : 0 < d) (k i : ℕ) :
    (tile d k).testBit i = true ↔ i < d*2^k ∧ i ≡ 0 [MOD d] := by
  induction k generalizing i with
  | zero =>
    rw [tile,show (1:ℕ)=2^0 from rfl,Nat.testBit_two_pow,decide_eq_true_eq,pow_zero,Nat.mul_one]
    constructor
    · rintro rfl; exact ⟨hd,.rfl⟩
    · rintro ⟨hi,h⟩
      change i%d = 0%d at h
      simpa only [Nat.mod_eq_of_lt hi,Nat.zero_mod] using h.symm
  | succ k ih =>
    let w := d*2^k
    have hw : w ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    rw [tile,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq,ih,ih]
    change (i<w ∧ _) ∨ (w ≤ i ∧ i-w<w ∧ _) ↔ _
    rw [show d*2^(k+1) = w+w by simp [w,pow_succ,Nat.mul_two,Nat.mul_add]]
    by_cases h : w ≤ i
    · have e : i-w ≡ i [MOD d] := by
        simpa only [Nat.sub_add_cancel h,Nat.add_zero] using (Nat.ModEq.rfl (a := i-w)).add hw.symm
      constructor
      · rintro (ha|ha)
        · omega
        · exact ⟨by omega,e.symm.trans ha.2.2⟩
      · rintro ⟨hi,hm⟩; exact Or.inr ⟨h,by omega,e.trans hm⟩
    · simp only [h,false_and,or_false]
      exact and_congr_left fun _ => by omega

private theorem bit_class {s n d i : ℕ} (hd : 2 < d) (ho : d%2=1) (hi : i<n) :
    (marks s n d).testBit i = true ↔ d ∣ s+4*i := by
  obtain ⟨hsmall,hbase,h4,ht⟩ := of_decide_eq_true (paramOK_of_odd s n d hd ho)
  let b := offset s d
  have eqv : b ≡ i [MOD d] ↔ d ∣ s+4*i := by
    have hzero := Nat.modEq_zero_iff_dvd.mpr hbase
    constructor
    · intro h
      exact Nat.modEq_zero_iff_dvd.mp (((h.mul_left 4).add_left s).symm.trans hzero)
    · intro h
      have h' := hzero.trans (Nat.modEq_zero_iff_dvd.mpr h).symm
      have hmul := Nat.ModEq.add_left_cancel' s h'
      exact Nat.ModEq.cancel_left_of_coprime h4 hmul
  rw [←eqv,marks,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,bit_period d (by omega)]
  change (b ≤ i ∧ i-b < d*2^(depth d n) ∧ i-b ≡ 0 [MOD d]) ↔ b ≡ i [MOD d]
  constructor
  · rintro ⟨hb,_,hr⟩
    simpa only [Nat.sub_add_cancel hb,Nat.zero_add] using (hr.add_right b).symm
  · intro h
    have hb : b ≤ i := by
      change b%d=i%d at h
      rw [Nat.mod_eq_of_lt hsmall] at h
      exact h.le.trans (Nat.mod_le i d)
    refine ⟨hb,by omega,?_⟩
    exact Nat.modEq_zero_iff_dvd.mpr ((Nat.modEq_iff_dvd' hb).mp h)

/-- Only the first crossing can occur when the next crossing is beyond the window. -/
def windowMark (start width d : ℕ) : ℕ :=
  let o := offset start d
  if width ≤ o then 0 else if width ≤ o+d then 2^o else marks start width d

private theorem windowMark_bit {s n d i : ℕ} (hd : 2<d) (ho : d%2=1) (hi : i<n) :
    (windowMark s n d).testBit i = true ↔ d ∣ s+4*i := by
  rw [←bit_class hd ho hi]
  unfold windowMark
  dsimp only
  split
  · rename_i hn
    simp only [marks,Nat.testBit_shiftLeft,decide_eq_false (by omega : ¬ offset s d ≤ i),Bool.false_and,Nat.zero_testBit]
  · split
    · rename_i hn
      rw [Nat.testBit_two_pow,decide_eq_true_eq,marks,Nat.testBit_shiftLeft,Bool.and_eq_true,
        decide_eq_true_eq,bit_period d (by omega)]
      obtain ⟨_,_,_,hspan⟩ := of_decide_eq_true (paramOK_of_odd s n d hd ho)
      constructor
      · rintro rfl; exact ⟨le_rfl,by omega,by rw [Nat.sub_self]⟩
      · rintro ⟨hlt,_,hm⟩
        change (i-offset s d)%d = 0%d at hm
        rw [Nat.mod_eq_of_lt (by omega),Nat.zero_mod] at hm
        omega
    · rfl

def windowUnion (s n : ℕ) (ds : List ℕ) := ds.foldl (fun a d => a ||| windowMark s n d) 0

/-- Check one packed window, with offsets measured in residue-three candidates. -/
def window (ds : List ℕ) (start packed pos width : ℕ) : Bool :=
  (packed >>> pos)%2^width == ((2^width-1) ^^^ ((windowUnion (start+4*pos) width ds)%2^width))

private theorem bit_fold (M : ℕ → ℕ) (start i : ℕ) (ds : List ℕ)
    (spec : ∀ d ∈ ds, (M d).testBit i = true ↔ d ∣ start+4*i) :
    (ds.foldl (fun a d => a ||| M d) 0).testBit i = true ↔ ∃ d ∈ ds, d ∣ start+4*i := by
  have aux (xs : List ℕ) (v : ℕ) (good : ∀ d ∈ xs, (M d).testBit i=true ↔ d ∣ start+4*i) :
      (xs.foldl (fun a d => a ||| M d) v).testBit i=true ↔ v.testBit i=true ∨ ∃ d ∈ xs, d∣start+4*i := by
    induction xs generalizing v with
    | nil => simp
    | cons d xs ih =>
      rw [List.foldl_cons,ih _ (fun j hj => good j (.tail _ hj)),Nat.testBit_or,Bool.or_eq_true,good d (.head _)]
      simp only [List.mem_cons,exists_eq_or_imp,or_assoc]
  simpa only [Nat.zero_testBit,Bool.false_eq_true,false_or] using aux ds 0 spec

private theorem bit_union (start n i : ℕ) (hi : i<n) (ds : List ℕ)
    (odds : ∀ d ∈ ds, 2<d ∧ d%2=1) :
    (marked start n ds).testBit i = true ↔ ∃ d ∈ ds, d ∣ start+4*i := by
  exact bit_fold _ _ _ ds (fun d hd => bit_class (odds d hd).1 (odds d hd).2 hi)

def Slice (ds : List ℕ) (L : PrimeLayout) (j start len : ℕ) : Prop :=
  ∀ i : Fin len, (pack (L.rows j)).testBit (start+i) =
    !((marked (L.start j) (Masks.span (L.rows j)) ds).testBit (start+i))

theorem Slice.append {ds L j a b c} (h : Slice ds L j a b) (h' : Slice ds L j (a+b) c) :
    Slice ds L j a (b+c) := by
  intro i
  by_cases hi : (i:ℕ)<b
  · exact h ⟨i,hi⟩
  · have ht := h' ⟨i-b,by have := i.isLt; omega⟩
    simpa only [show a+b+(i-b)=a+i by omega] using ht

theorem slice_of_window {ds L j a b} (odds : ∀ d ∈ ds, 2<d ∧ d%2=1)
    (fits : a+b ≤ Masks.span (L.rows j))
    (test : window ds (L.start j) (pack (L.rows j)) a b = true) : Slice ds L j a b := by
  intro i
  have hi := i.isLt
  have h := congrArg (fun n : ℕ => n.testBit i) (beq_iff_eq.mp test)
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_xor,
    Nat.testBit_two_pow_sub_one,decide_eq_true hi,Bool.true_and,Bool.true_xor] at h
  rw [h]
  congr 1
  apply Bool.eq_iff_iff.mpr
  unfold windowUnion
  rw [bit_fold _ _ _ ds (fun d hd => windowMark_bit (odds d hd).1 (odds d hd).2 hi),
    bit_union _ _ _ (by omega) _ odds]
  simp only [show L.start j+4*a+4*(i:ℕ)=L.start j+4*(a+i) by omega]

private theorem pack_high (rows : List Masks.Row) (i : ℕ) (h : Masks.span rows ≤ i) :
    (pack rows).testBit i = false := by
  induction rows generalizing i with
  | nil => exact Nat.zero_testBit _
  | cons row rs ih =>
    obtain ⟨w,v⟩ := row
    change w+Masks.span rs ≤ i at h
    rw [pack,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,ih (i-w) (by omega)]
    simp only [decide_eq_false (by omega : ¬i<w),Bool.false_and,Bool.and_false,Bool.or_self]

theorem matches_of_slices {ds L j length} (hspan : Masks.span (L.rows j) = length)
    (h : Slice ds L j 0 length) : maskMatches ds L j = true := by
  unfold maskMatches
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_mod_two_pow]
  by_cases hi : i<Masks.span (L.rows j)
  · simpa only [decide_eq_true hi,Bool.true_and,Bool.true_xor,Nat.zero_add] using h ⟨i,hspan ▸ hi⟩
  · simp only [decide_eq_false hi,Bool.false_and,Bool.false_xor]
    exact pack_high _ _ (by omega)

end Sarkozy.PaperNumbers.HistogramReplay.BitSieve
