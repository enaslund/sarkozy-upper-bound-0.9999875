module

public import Supplement.SelectedHistogramMasks

/-! A sparse decoder for the 64-bit rows used by the greedy price replay. -/

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.Masks

/-- Binary search for the highest set bit in a known interval of bit indices. -/
def bitSearch : ℕ → ℕ → ℕ → ℕ
  | 0, _, lo => lo
  | levels+1, b, lo =>
    let mid := lo+2^levels
    if 2^mid ≤ b then bitSearch levels b mid else bitSearch levels b lo

private theorem bitSearch_spec (l b lo : ℕ) (hb : b ≠ 0) (hl : lo ≤ b.log2)
    (hh : b.log2 < lo+2^l) : bitSearch l b lo = b.log2 := by
  induction l generalizing lo with
  | zero => simp only [pow_zero] at hh; change lo = b.log2; omega
  | succ l ih =>
    rw [show 2^(l+1) = 2^l+2^l by rw [pow_succ,Nat.mul_two]] at hh
    change (if 2^(lo+2^l) ≤ b then bitSearch l b (lo+2^l) else bitSearch l b lo) = b.log2
    split
    · rename_i hm
      exact ih _ ((Nat.le_log2 hb).mpr hm) (by omega)
    · rename_i hm
      exact ih _ hl ((Nat.log2_lt hb).mpr (by omega))

/-- All emitted carrier words have at most 64 bits. The fallback preserves the
public decoder's meaning on arbitrary input rows. -/
def topBit (b : ℕ) : ℕ := if b < 2^64 then bitSearch 6 b 0 else b.log2

private theorem topBit_eq (b : ℕ) (hb : b ≠ 0) : topBit b = b.log2 := by
  unfold topBit
  split
  · rename_i h
    exact bitSearch_spec 6 b 0 hb (Nat.zero_le _) ((Nat.log2_lt hb).mpr h)
  · rfl

def emit (s : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | fuel+1, bits, acc => if bits = 0 then acc else
    let k := topBit bits
    emit s fuel (bits % 2^k) ((s+4*k)::acc)

private theorem high_split (s n b : ℕ) (hb : b ≠ 0) (hlt : b.log2 < n) :
    labels s (n,b) = labels s (b.log2,b % 2^b.log2) ++ [s+4*b.log2] := by
  let k := b.log2
  have hnk : n = (k+1)+(n-(k+1)) := by omega
  unfold labels
  change ((List.range' s n 4).filter fun p => b.testBit ((p-s)/4)) = _
  rw [hnk,← List.range'_append,List.filter_append]
  have hempty : ((List.range' (s+4*(k+1)) (n-(k+1)) 4).filter fun p => b.testBit ((p-s)/4)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp
    obtain ⟨j,_,rfl⟩ := List.mem_range'.mp hp
    have hbit : b < 2^((s+4*(k+1)+4*j-s)/4) := (Nat.log2_lt hb).mp (by dsimp [k]; omega)
    simp [Nat.testBit_lt_two_pow hbit]
  rw [hempty,List.append_nil,List.range'_concat,List.filter_append]
  have heq : ((List.range' s k 4).filter fun p => b.testBit ((p-s)/4)) =
      ((List.range' s k 4).filter fun p => (b%2^k).testBit ((p-s)/4)) := by
    apply List.filter_congr
    intro p hp
    obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp hp
    rw [Nat.testBit_mod_two_pow,decide_eq_true (show (s+4*j-s)/4<k by omega),Bool.true_and]
  rw [heq]
  simp [k,Nat.testBit_log2 hb]

private theorem emit_spec (s fuel n b : ℕ) (acc : List ℕ) (hn : n ≤ fuel) (hb : b < 2^n) :
    emit s fuel b acc = labels s (n,b) ++ acc := by
  induction fuel generalizing n b acc with
  | zero =>
    have : n = 0 := by omega
    simp [this,emit,labels]
  | succ f ih =>
    by_cases hz : b = 0
    · simp [emit,hz,labels]
    · have hk : b.log2 < n := (Nat.log2_lt hz).mpr hb
      rw [emit,ite_eq_right hz,topBit_eq b hz,high_split _ _ _ hz hk,List.append_assoc]
      apply ih
      · omega
      · apply Nat.mod_lt
        positivity


private theorem labels_mod (s w b : ℕ) : labels s (w,b%2^w) = labels s (w,b) := by
  apply List.filter_congr
  intro p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_range'.mp hp
  rw [Nat.testBit_mod_two_pow,decide_eq_true (show (s+4*i-s)/4<w by omega),Bool.true_and]

private theorem labels_split (s a c b : ℕ) :
    labels s (a+c,b) = labels s (a,b) ++ labels (s+4*a) (c,b >>> a) := by
  unfold labels
  simp only [← List.range'_append,List.filter_append]
  congr 1
  apply List.filter_congr
  intro p hp
  obtain ⟨i,_,rfl⟩ := List.mem_range'.mp hp
  rw [Nat.testBit_shiftRight,show (s+4*a+4*i-s)/4=a+(s+4*a+4*i-(s+4*a))/4 by omega]

/-- Interpret large serialized words in 64-bit slices. -/
def emitWords : ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0,s,w,b,acc => emit s w (b%2^w) acc
  | f+1,s,w,b,acc => if w ≤ 64 then emit s w (b%2^w) acc
    else emit s 64 (b%2^64) (emitWords f (s+256) (w-64) (b >>> 64) acc)

private theorem emitWords_spec (s f w b : ℕ) (acc : List ℕ) :
    emitWords f s w b acc = labels s (w,b) ++ acc := by
  induction f generalizing s w b acc with
  | zero => rw [emitWords,emit_spec _ _ _ _ _ le_rfl (Nat.mod_lt _ (by positivity)),labels_mod]
  | succ f ih =>
    rw [emitWords]
    split
    · rw [emit_spec _ _ _ _ _ le_rfl (Nat.mod_lt _ (by positivity)),labels_mod]
    · rename_i h
      rw [emit_spec _ _ _ _ _ le_rfl (Nat.mod_lt _ (by positivity)),labels_mod,ih]
      nth_rw 2 [show w = 64 + (w-64) by omega]
      rw [labels_split,List.append_assoc]

/-- Read only the set bits of the mask words, returning increasing labels. -/
def sparseDecode (s : ℕ) : List Row → List ℕ
  | [] => []
  | (w,b)::rows => emitWords (w/64) s w b (sparseDecode (s+4*w) rows)

theorem sparseDecode_eq (s : ℕ) (rows : List Row) : sparseDecode s rows = decode s rows := by
  induction rows generalizing s with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨w,b⟩ := row
    rw [sparseDecode,emitWords_spec,ih,decode]

end Sarkozy.PaperNumbers.HistogramReplay.Masks
