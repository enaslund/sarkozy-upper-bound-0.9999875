module

public import Supplement.SelectedUpperRowCycleVerified
public import Supplement.SelectedUpperRowDoubleBound
public import Sarkozy.DLK.Basic

/-! Both matching-field rows are proved at all selected upper intervals. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.BlockRows Sarkozy.UpperRecords
  Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.FiveType.TwoCoord Sarkozy.BlockInputs

theorem ordinary_matching_field (k : Fin 310) (p : ℕ) [Fact p.Prime]
    (h3 : p%4=3) (hp : (bandOf k).1≤p) (W : WeilBound (ZMod p))
    (four : Extraction.FourCycleBound p) (n : TailNonempty p) :
    PrimeForms true .E (rowLaw2 (tailFieldLaws p n) .E rfl .E) (rowLaw2 (tailFieldLaws p n) .F rfl .E)
      (√(p:ℝ))⁻¹ ((entry k).prices true .E) (bandOrd k .E).h where
  mid he := False.elim (he rfl)
  marL _ b hb := DoubleE.physical_marginal k hp h3 W n b hb
  matching he := False.elim (he rfl)
  joint he := False.elim (he rfl)
  fold b hb := by
    have h0 := (DoubleE.band_prices k).1.trans hp
    have hp18 : 18≤p := by omega
    apply OrdinaryEdge.transfer hp18 n b hb
    apply DoubleE.model k hp h3 W four (univ.image b)
    · exact card_image_le.trans (by decide : (univ : Finset OrdinaryEdge.Q).card≤6)
    · intro x
      simpa only [one_div] using OrdinaryEdge.pinned_weight hp18 n b hb x

/-- The full and layered field rows on both ordinary and reserved factors. -/
def PhysicalRowsOtherFields (k : Fin 310) : Prop :=
  ∀ (f : FieldTy), f≠.E → ∀ (p : ℕ) [Fact p.Prime], p%4=3 → (bandOf k).1 ≤ p → p < (bandOf k).2 →
    WeilBound (ZMod p) → (2:ℝ)^20 ≤ p → ∀ n : TailNonempty p,
    let W := tailFieldLaws p n
    let v := (entry k).prices
    PrimeForms true f (rowLaw2 W .E rfl f) (rowLaw2 W .F rfl f) (√(p:ℝ))⁻¹ (v true (toFType f)) (bandOrd k f).h ∧
    PrimeForms false f (rowLaw1 W .E rfl f) (rowLaw1 W .F rfl f) (√(p:ℝ))⁻¹ (v false (toFType f)) (bandRes k f).h

theorem PhysicalRowsOtherFields.toPhysicalRows {k : Fin 310} (H : PhysicalRowsOtherFields k)
    (four : Target.FourCycle) : PhysicalRows k := by
  intro f p _ h3 hlo hhi W h20 n
  by_cases hf : f=.E
  · subst f
    exact ⟨ordinary_matching_field k p h3 hlo W (DLK.fourCycleBound four (by omega)) n,
      reserved_matching_field k p h3 hlo W n⟩
  · exact H f hf p h3 hlo hhi W h20 n

end Sarkozy.RecordInduction.UpperPrime.JointRows
