module

public import Supplement.SelectedUpperRowVerified
public import Supplement.SelectedUpperRowReservedEdgeLaw
public import Supplement.SelectedUpperRowCycleBound

/-! The reserved matching-field row follows at every one of the 310 selected intervals. -/
@[expose] public section

namespace Sarkozy.RecordInduction.UpperPrime.JointRows

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.BlockRows Sarkozy.UpperRecords
  Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.FiveType.TwoCoord Sarkozy.BlockInputs

theorem reserved_matching_field (k : Fin 310) (p : ℕ) [Fact p.Prime]
    (h3 : p%4=3) (hp : (bandOf k).1≤p) (W : WeilBound (ZMod p)) (n : TailNonempty p) :
    PrimeForms false .E (rowLaw1 (tailFieldLaws p n) .E rfl .E) (rowLaw1 (tailFieldLaws p n) .F rfl .E)
      (√(p:ℝ))⁻¹ ((entry k).prices false .E) (bandRes k .E).h where
  mid he := False.elim (he rfl)
  marL h := by rcases h with h | h <;> cases h
  matching he := False.elim (he rfl)
  joint he := False.elim (he rfl)
  fold b hb := by
    have h0 := (RowFoldE.band_prices k).1.trans hp
    have hp9 : 9≤p := by omega
    apply ReservedEdge.transfer hp9 n b hb
    apply RowFoldE.model k hp h3 W (univ.image b)
    · exact card_image_le.trans (by decide : (univ : Finset ReservedEdge.Q).card ≤ 3)
    · intro x
      simpa only [one_div] using ReservedEdge.pinned_weight hp9 n b hb x

/-- The five physical row families that remain after discharging the reserved matching field. -/
def PhysicalRowsExceptReservedE (k : Fin 310) : Prop :=
  ∀ (f : FieldTy) (p : ℕ) [Fact p.Prime], p%4=3 → (bandOf k).1 ≤ p → p < (bandOf k).2 →
    WeilBound (ZMod p) → (2:ℝ)^20 ≤ p → ∀ n : TailNonempty p,
    let W := tailFieldLaws p n
    let v := (entry k).prices
    PrimeForms true f (rowLaw2 W .E rfl f) (rowLaw2 W .F rfl f) (√(p:ℝ))⁻¹ (v true (toFType f)) (bandOrd k f).h ∧
    (f ≠ .E → PrimeForms false f (rowLaw1 W .E rfl f) (rowLaw1 W .F rfl f)
      (√(p:ℝ))⁻¹ (v false (toFType f)) (bandRes k f).h)

theorem PhysicalRowsExceptReservedE.toPhysicalRows {k : Fin 310} (H : PhysicalRowsExceptReservedE k) :
    PhysicalRows k := by
  intro f p _ h3 hlo hhi W h20 n
  obtain ⟨ho,hr⟩ := H f p h3 hlo hhi W h20 n
  refine ⟨ho,?_⟩
  by_cases hf : f=.E
  · subst f
    exact reserved_matching_field k p h3 hlo W n
  · exact hr hf

end Sarkozy.RecordInduction.UpperPrime.JointRows
