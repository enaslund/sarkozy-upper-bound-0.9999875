module

public import Supplement.SelectedHistogramWordCount
public import Supplement.SelectedHistogramPartStream

/-! Replay the constant-weight greedy scan on packed prime masks. A slice
which fits in the current block uses only its population count. At a single
block boundary, rank selection recovers the new physical prime head. -/

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay.WordFold

open PartFold WordCount Sarkozy.PartV

/-- The prime with a given zero-based rank among the set bits of a slice. -/
def select : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, s, bits, rank => ((Masks.labels s (8,bits))[rank]?).getD 0
  | d+1, s, bits, rank =>
    let bytes := 2^d
    let n := count bytes bits
    if rank < n then select d s bits rank
    else select d (s+4*(8*bytes)) (bits >>> (8*bytes)) (rank-n)

theorem select_spec (d s bits rank : ℕ) (hd : d ≤ 4) :
    select d s bits rank = ((Masks.labels s (8*2^d,bits))[rank]?).getD 0 := by
  induction d generalizing s bits rank with
  | zero => rfl
  | succ d ih =>
    have hbytes : 2^d ≤ 16 := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d ≤ 4))
    rw [show 8*2^(d+1) = 8*2^d+8*2^d by ring,labels_split,select,
      count_eq_length hbytes s bits]
    split
    · rename_i h
      rw [List.getElem?_append_left h]
      exact ih _ _ _ (by omega)
    · rename_i h
      rw [List.getElem?_append_right (by omega : (Masks.labels s (8*2^d,bits)).length ≤ rank)]
      exact ih _ _ _ (by omega)

structure Scan where
  carry : Carry
  closed : List (ℕ × ℕ)
  deriving DecidableEq

def receipt (c : Carry) : ℕ × ℕ :=
  ((2^16*c.used) ⌈/⌉ integerBudget, c.first.getD 0)

def push (w : ℕ) (st : Scan) (p : ℕ) : Scan :=
  if st.carry.used+w ≤ integerBudget then
    ⟨⟨some (st.carry.first.getD p),st.carry.used+w⟩,st.closed⟩
  else ⟨⟨some p,w⟩,receipt st.carry :: st.closed⟩

private theorem fit (xs : List ℕ) (w head used : ℕ) (closed : List (ℕ × ℕ))
    (h : used + xs.length*w ≤ integerBudget) :
    xs.foldl (push w) ⟨⟨some head,used⟩,closed⟩ =
      ⟨⟨some head,used + xs.length*w⟩,closed⟩ := by
  induction xs generalizing used with
  | nil => simp
  | cons p ps ih =>
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul] at h ⊢
    rw [List.foldl_cons]
    have hs : push w ⟨⟨some head,used⟩,closed⟩ p = ⟨⟨some head,used+w⟩,closed⟩ := by
      simp [push,show used+w ≤ integerBudget by omega]
    rw [hs,ih (used+w) (by omega)]
    congr 2
    omega

private theorem cross (xs : List ℕ) (w head used k : ℕ) (closed : List (ℕ × ℕ))
    (hk : k < xs.length) (h₁ : used+k*w ≤ integerBudget)
    (h₂ : integerBudget < used+(k+1)*w) (h₃ : (xs.length-k)*w ≤ integerBudget) :
    xs.foldl (push w) ⟨⟨some head,used⟩,closed⟩ =
    ⟨⟨some ((xs[k]?).getD 0),(xs.length-k)*w⟩,receipt ⟨some head,used+k*w⟩ :: closed⟩ := by
  have hlen := List.length_take_of_le (Nat.le_of_lt hk)
  have hrest : xs.length-k = (xs.length-(k+1))+1 := by omega
  have hsum : w+(xs.drop (k+1)).length*w = (xs.length-k)*w := by
    rw [List.length_drop,hrest,Nat.add_mul,Nat.one_mul,Nat.add_comm]
  have hcut : xs = xs.take k ++ xs[k]::xs.drop (k+1) := by
    rw [List.getElem_cons_drop,List.take_append_drop]
  nth_rw 1 [hcut]
  have hpref : used+(xs.take k).length*w ≤ integerBudget := by rwa [hlen]
  rw [List.foldl_append,fit _ _ _ _ _ hpref,hlen,List.foldl_cons]
  have hstep : push w ⟨⟨some head,used+k*w⟩,closed⟩ xs[k] =
      ⟨⟨some xs[k],w⟩,receipt ⟨some head,used+k*w⟩ :: closed⟩ := by
    rw [push,ite_eq_right]
    simpa only [Nat.add_mul,Nat.one_mul,Nat.add_assoc] using Nat.not_le.mpr h₂
  have hsuff : w+(xs.drop (k+1)).length*w ≤ integerBudget := by rwa [hsum]
  rw [hstep,fit _ _ _ _ _ hsuff,hsum,List.getElem?_eq_getElem hk]
  rfl

/-- General fallback also handles empty carries and multiple crossings. -/
def advance (w s bits : ℕ) (st : Scan) : Scan :=
  let n := count 16 bits
  match st.carry.first with
  | some head =>
    let used := st.carry.used
    if used+n*w ≤ integerBudget then ⟨⟨some head,used+n*w⟩,st.closed⟩
    else
      let k := (integerBudget-used)/w
      if k<n ∧ used+k*w ≤ integerBudget ∧ integerBudget < used+(k+1)*w ∧ (n-k)*w ≤ integerBudget then
        ⟨⟨some (select 4 s bits k),(n-k)*w⟩,receipt ⟨some head,used+k*w⟩ :: st.closed⟩
      else (Masks.labels s (128,bits)).foldl (push w) st
  | none => (Masks.labels s (128,bits)).foldl (push w) st

theorem advance_spec (w s bits : ℕ) (st : Scan) :
    advance w s bits st = (Masks.labels s (128,bits)).foldl (push w) st := by
  obtain ⟨⟨_ | head,used⟩,closed⟩ := st
  · rfl
  · unfold advance
    simp only [count_eq_length (by decide : 16 ≤ 16) s bits,select_spec 4 s bits _ (by decide)]
    split
    · exact (fit _ _ _ _ _ ‹_›).symm
    · split
      · rename_i h
        exact (cross _ _ _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2).symm
      · rfl

def foldWord (w : ℕ) : ℕ → ℕ → ℕ → ℕ → Scan → Scan
  | 0,s,width,bits,st => (Masks.labels s (width,bits)).foldl (push w) st
  | f+1,s,width,bits,st =>
    if 128 ≤ width then foldWord w f (s+512) (width-128) (bits >>> 128) (advance w s bits st)
    else (Masks.labels s (width,bits)).foldl (push w) st

theorem foldWord_spec (w f s width bits : ℕ) (st : Scan) :
    foldWord w f s width bits st = (Masks.labels s (width,bits)).foldl (push w) st := by
  induction f generalizing s width bits st with
  | zero => rfl
  | succ f ih =>
    rw [foldWord]
    split
    · rename_i h
      rw [ih,advance_spec]
      nth_rw 2 [show width = 128+(width-128) by omega]
      rw [labels_split,List.foldl_append]
    · rfl

def foldRows (w : ℕ) (s : ℕ) (rows : List Masks.Row) (st : Scan) : Scan :=
  match rows with
  | [] => st
  | (width,bits)::rs =>
    foldRows w (s+4*width) rs (foldWord w (width/128) s width bits st)

theorem foldRows_spec (w s : ℕ) (rows : List Masks.Row) (st : Scan) :
    foldRows w s rows st = (Masks.decode s rows).foldl (push w) st := by
  induction rows generalizing s st with
  | nil => rfl
  | cons row rs ih =>
    obtain ⟨width,bits⟩ := row
    rw [foldRows,ih,foldWord_spec,Masks.decode,List.foldl_append]

def priced (st : Scan) : PartFold.State := ⟨st.carry, PartStream.prices st.closed⟩

private theorem priced_push (w p : ℕ) (st : Scan) :
    priced (push w st p) = step w (priced st) p := by
  unfold push priced step
  split <;> rfl

private theorem priced_fold (w : ℕ) (xs : List ℕ) (st : Scan) :
    priced (xs.foldl (push w) st) = xs.foldl (step w) (priced st) := by
  induction xs generalizing st with
  | nil => rfl
  | cons p ps ih => rw [List.foldl_cons,List.foldl_cons,ih,priced_push]

/-- Checking heads and buckets on a mask suffices for both unchanged physical prices. -/
theorem transition_of_scan (s w : ℕ) (rows : List Masks.Row) (start stop : Carry)
    (heads : List (ℕ × ℕ))
    (h : foldRows w s rows ⟨start,[]⟩ = ⟨stop,heads.reverse⟩) :
    (Masks.decode s rows).foldl (step w) ⟨start,[]⟩ =
      ⟨stop,(PartStream.prices heads).reverse⟩ := by
  have he := congrArg priced h
  rw [foldRows_spec,priced_fold] at he
  simpa only [priced,PartStream.prices,List.map_reverse,List.map_nil] using he

end Sarkozy.PaperNumbers.HistogramReplay.WordFold
