module

public import Supplement.SelectedHistogramPrimePartZero
public import Supplement.SelectedHistogramPrimePartOne

/-! Physical prime counts for the first two parts. The count of a decoded mask
depends only on its checked bits. Bounded subtotals keep the certificate small. -/

@[expose] public section

namespace Sarkozy.PaperNumbers.HistogramReplay

private def bitCount (mask : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => bitCount mask n + (mask.testBit n).toNat

private theorem labels_length (start mask n : ℕ) :
    (Masks.labels start (n,mask)).length = bitCount mask n := by
  induction n with
  | zero => simp [Masks.labels,bitCount]
  | succ n ih =>
    unfold Masks.labels at ih ⊢
    simp only [List.range'_concat,List.filter_append,List.length_append,bitCount]
    rw [ih]
    cases h : mask.testBit n <;> simp [h]

private def maskCount (rows : List Masks.Row) : ℕ :=
  (rows.map fun row => bitCount row.2 row.1).sum

private theorem decode_length (start : ℕ) (rows : List Masks.Row) :
    (Masks.decode start rows).length = maskCount rows := by
  induction rows generalizing start with
  | nil => simp [Masks.decode,maskCount]
  | cons row rows ih =>
    rcases row with ⟨n,mask⟩
    rw [Masks.decode,List.length_append,labels_length,ih]
    rfl

private def subtotal (L : PrimeLayout) (start width : ℕ) : ℕ :=
  ((List.range' start width).map fun j => maskCount (L.rows j)).sum

private theorem subtotal_append (L : PrimeLayout) (start a b : ℕ) :
    subtotal L start (a+b) = subtotal L start a + subtotal L (start+a) b := by
  unfold subtotal
  rw [← List.range'_append_1,List.map_append,List.sum_append]

private def Verified (L : PrimeLayout) (start : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | (width,total) :: cs => subtotal L start width = total ∧ Verified L (start+width) cs

private theorem join_counts {L : PrimeLayout} (start : ℕ) (cs : List (ℕ × ℕ))
    (h : Verified L start cs) :
    subtotal L start (cs.map Prod.fst).sum = (cs.map Prod.snd).sum := by
  induction cs generalizing start with
  | nil => simp [subtotal]
  | cons c cs ih =>
    rcases c with ⟨width,total⟩
    obtain ⟨hw,hr⟩ := h
    simp only [List.map_cons,List.sum_cons,subtotal_append,hw,ih _ hr]

private theorem physical_count {L : PrimeLayout} (v : L.Valid) (cs : List (ℕ × ℕ))
    (hw : (cs.map Prod.fst).sum = L.numBins) (h : Verified L 0 cs) :
    (primeList L.part).length = (cs.map Prod.snd).sum := by
  rw [PrimeLayout.primeList_eq v,List.length_flatMap]
  have he : (fun j => (L.labels j).length) = fun j => maskCount (L.rows j) :=
    funext fun j => decode_length (L.start j) (L.rows j)
  rw [he,PrimeLayout.bins,List.range_eq_range',← hw]
  exact join_counts _ _ h

namespace PrimePartZero

private def counts : List (ℕ × ℕ) := [
  (8,4777), (8,4772), (8,4851), (8,4873), (8,4937), (8,4944),
  (8,4968), (8,4995), (8,5015), (8,5174), (7,4253)]

private theorem count0 : subtotal layout 0 8 = 4777 := by decide +kernel
private theorem count1 : subtotal layout 8 8 = 4772 := by decide +kernel
private theorem count2 : subtotal layout 16 8 = 4851 := by decide +kernel
private theorem count3 : subtotal layout 24 8 = 4873 := by decide +kernel
private theorem count4 : subtotal layout 32 8 = 4937 := by decide +kernel
private theorem count5 : subtotal layout 40 8 = 4944 := by decide +kernel
private theorem count6 : subtotal layout 48 8 = 4968 := by decide +kernel
private theorem count7 : subtotal layout 56 8 = 4995 := by decide +kernel
private theorem count8 : subtotal layout 64 8 = 5015 := by decide +kernel
private theorem count9 : subtotal layout 72 8 = 5174 := by decide +kernel
private theorem count10 : subtotal layout 80 7 = 4253 := by decide +kernel

theorem prime_count : (primeList 0).length = 53559 := by
  have checked : Verified layout 0 counts :=
    ⟨count0,count1,count2,count3,count4,count5,count6,count7,count8,count9,count10,True.intro⟩
  have h := physical_count valid counts (by decide +kernel) checked
  rw [show layout.part = 0 from rfl,
    show (counts.map Prod.snd).sum = 53559 from by decide +kernel] at h
  exact h

end PrimePartZero

namespace PrimePartOne

private def counts : List (ℕ × ℕ) := [
  (8,4741), (8,5216), (8,5193), (8,5311), (8,5350), (8,5356),
  (8,5398), (8,5428), (8,5484), (8,5559), (8,5111)]

private theorem count0 : subtotal layout 0 8 = 4741 := by decide +kernel
private theorem count1 : subtotal layout 8 8 = 5216 := by decide +kernel
private theorem count2 : subtotal layout 16 8 = 5193 := by decide +kernel
private theorem count3 : subtotal layout 24 8 = 5311 := by decide +kernel
private theorem count4 : subtotal layout 32 8 = 5350 := by decide +kernel
private theorem count5 : subtotal layout 40 8 = 5356 := by decide +kernel
private theorem count6 : subtotal layout 48 8 = 5398 := by decide +kernel
private theorem count7 : subtotal layout 56 8 = 5428 := by decide +kernel
private theorem count8 : subtotal layout 64 8 = 5484 := by decide +kernel
private theorem count9 : subtotal layout 72 8 = 5559 := by decide +kernel
private theorem count10 : subtotal layout 80 8 = 5111 := by decide +kernel

theorem prime_count : (primeList 1).length = 58147 := by
  have checked : Verified layout 0 counts :=
    ⟨count0,count1,count2,count3,count4,count5,count6,count7,count8,count9,count10,True.intro⟩
  have h := physical_count valid counts (by decide +kernel) checked
  rw [show layout.part = 1 from rfl,
    show (counts.map Prod.snd).sum = 58147 from by decide +kernel] at h
  exact h

end PrimePartOne

end Sarkozy.PaperNumbers.HistogramReplay
