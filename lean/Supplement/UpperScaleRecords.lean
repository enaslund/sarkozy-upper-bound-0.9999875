module

public import Supplement.UpperScaleCompletion
public import Supplement.UpperScaleRows

/-! # The upper completion records used in the final comparison prices

On a low band the ordinary LL coefficient is one, all other ordinary weights
and every reserved weight are scaled, and precisely two root inputs change.
The nine high bands use the original records verbatim.
-/

@[expose] public section

namespace Sarkozy.RecordInduction.UpperScale

open Sarkozy.UpperRecords Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.FiveType.TwoCoord

def record (i : Fin 310) : CompletionRecord :=
  if i.val < 301 then refineRecord (base i) (row i).factor (rootCap i) (row i).layer
  else base i

theorem record_pos (i : Fin 310) : (record i).Positive := by
  unfold record
  split_ifs with h
  · obtain ⟨_, _, hh, _, hd, hk, _⟩ := checked i h
    exact refine_positive (CompletionData.record_positive i) hh hd hk
  · exact CompletionData.record_positive i

theorem record_completes (i : Fin 310) : (record i).Completes := by
  unfold record
  split_ifs with h
  · obtain ⟨_, _, hh, _, _, _, hLD, hDL, hLL, _⟩ := checked i h
    exact refine_completes (CompletionData.record_positive i) (CompletionData.record_completes i)
      hh hLD hDL hLL
  · exact CompletionData.record_completes i

noncomputable def weights (i : Fin 310) := (record i).weights (record_pos i)

theorem weights_ok (i : Fin 310) :
    WeightsOK (weights i) (record i).ordinary (record i).reserved (record i).realCap :=
  (record i).weightsOK (record_pos i) (record_completes i)

theorem root_d_low (i : Fin 310) (hi : i.val < 301) :
    ((record i).ordinary .L).d = rootCap i := by simp [record, hi, CompletionRecord.ordinary, toFType, refineRecord]

theorem root_d_high (i : Fin 310) (hi : 301 ≤ i.val) :
    ((record i).ordinary .L).d = (bandOrd i .L).d := by simp [record, Nat.not_lt.mpr hi, base, bandOrd]

theorem ordinary_other (i : Fin 310) (f : FieldTy) (hf : f ≠ .L) :
    (record i).ordinary f = bandOrd i f := by
  unfold record
  split_ifs <;> cases f <;> first | rfl | exact False.elim (hf rfl)

theorem ordinary_rows (i : Fin 310) (f : FieldTy) :
    ((record i).ordinary f).f = (bandOrd i f).f ∧
    ((record i).ordinary f).h = (bandOrd i f).h ∧ ((record i).ordinary f).M = (bandOrd i f).M := by
  unfold record
  split_ifs <;> cases f <;> exact ⟨rfl, rfl, rfl⟩

theorem reserved_eq (i : Fin 310) : (record i).reserved = bandRes i := by
  unfold record
  split_ifs <;> rfl

theorem cap_LL (i : Fin 310) : (record i).realCap .L .L = (selectedLayer i : ℝ) := by
  unfold record selectedLayer
  split_ifs <;> rfl

theorem cap_other (i : Fin 310) (t u : PType) (hu : (t, u) ≠ (.L, .L)) :
    (record i).realCap t u = bandCap i t u := by
  unfold record
  split_ifs
  · cases t <;> cases u <;> first | rfl | exact False.elim (hu rfl)
  · rfl

theorem ordinary_weight (i : Fin 310) (t u : PType) :
    (record i).w t u = if (t, u) = (.L, .L) then (base i).w t u
      else factor i * (base i).w t u := by
  unfold record factor
  split_ifs <;> cases t <;> cases u <;> simp_all [refineRecord]

theorem reserved_weight (i : Fin 310) (t u : PType) :
    (record i).v t u = factor i * (base i).v t u := by
  unfold record factor
  split_ifs <;> simp [refineRecord]

end Sarkozy.RecordInduction.UpperScale
