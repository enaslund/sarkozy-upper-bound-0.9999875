module

public import Sarkozy.UpperRecords.CompletionCertificate

/-!
# Cross-weighted upper completion

In each low upper band, the ordinary LL weight remains one. The other
ordinary weights and all reserved weights acquire the same positive factor.
Only the ordinary L root input and the LL layer cap change.
-/

@[expose] public section

namespace Sarkozy.RecordInduction.UpperScale

open Sarkozy.PartV Sarkozy.UpperRecords

def refineRecord (R : CompletionRecord) (h d k : ℚ) : CompletionRecord :=
  { R with
    w := fun a b => if a = .L ∧ b = .L then R.w a b else h * R.w a b
    v := fun a b => h * R.v a b
    ord := fun f => if f = .L then { R.ord f with d := d } else R.ord f
    cap := fun a b => if a = .L ∧ b = .L then k else R.cap a b }

theorem refine_positive {R : CompletionRecord} {h d k : ℚ}
    (hR : R.Positive) (hh : 0 < h) (hd : 0 < d) (hk : 0 < k) :
    (refineRecord R h d k).Positive := by
  obtain ⟨hLL, hw, hv, hcap, ho, hr⟩ := hR
  refine ⟨by simpa [refineRecord] using hLL, ?_, fun a b => mul_pos hh (hv a b),
    ?_, ?_, hr⟩
  · intro a b
    by_cases hab : a = .L ∧ b = .L
    · simpa [refineRecord, hab] using hw a b
    · simpa [refineRecord, hab] using mul_pos hh (hw a b)
  · intro a b
    by_cases hab : a = .L ∧ b = .L
    · simpa [refineRecord, hab] using hk
    · simpa [refineRecord, hab] using hcap a b
  · intro f
    by_cases hf : f = .L
    · simpa [refineRecord, hf, CompletionRecord.InputPositive] using And.intro hd (ho f).2
    · simpa [refineRecord, hf] using ho f

private theorem scale_slice {I : CompletionInput} {a : PType → ℚ} {h : ℚ}
    (old : SliceOK I a) (hh : 0 ≤ h) : SliceOK I (fun s => h * a s) := by
  obtain ⟨hD, hS, hR, hC⟩ := old
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left hD hh
  · simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left hS hh
  · simpa only [mul_add, mul_left_comm] using mul_le_mul_of_nonneg_left hR hh
  · calc (h * a .R) ^ 2 = h ^ 2 * a .R ^ 2 := mul_pow _ _ _
         _ ≤ h ^ 2 * (a .C * a .S) := mul_le_mul_of_nonneg_left hC (sq_nonneg h)
         _ = (h * a .C) * (h * a .S) := by ring

/-- The ordinary root gate in each orientation and the LL layer gate are the
three comparisons used to choose the band's scaling factor. -/
theorem refine_completes {R : CompletionRecord} {h d k : ℚ}
    (hR : R.Positive) (hC : R.Completes) (hh : 0 < h)
    (hLD : d ≤ h * R.w .L .D) (hDL : d ≤ h * R.w .D .L)
    (hK : k ≤ h * R.v .L .L) :
    (refineRecord R h d k).Completes := by
  refine ⟨?_, ?_, ?_⟩
  · intro c t
    have old := scale_slice (hC.1 c t) hh.le
    cases t with
    | L =>
      by_cases hc : c = 0
      · simpa [SliceOK, refineRecord, slice, PType.field, hc, hR.1] using And.intro hDL old.2
      · simpa [SliceOK, refineRecord, slice, PType.field, hc, hR.1] using And.intro hLD old.2
    | D | S | R | C =>
      by_cases hc : c = 0 <;> simpa [SliceOK, refineRecord, slice, PType.field, hc] using old
  · intro c t
    have old := scale_slice (hC.2.1 c t) hh.le
    by_cases hc : c = 0 <;> simpa [SliceOK, refineRecord, slice, hc] using old
  · intro a b
    by_cases hab : a = .L ∧ b = .L
    · obtain ⟨rfl, rfl⟩ := hab
      simpa [refineRecord, hR.1] using hK
    · simpa [refineRecord, hab, mul_left_comm] using
        mul_le_mul_of_nonneg_left (hC.2.2 a b) hh.le

end Sarkozy.RecordInduction.UpperScale
