module

public import Supplement.SelectedUpperRowRemaining
public import Supplement.SelectedUpperRowPathClosing
public import Supplement.SelectedUpperRowPathApproximation
public import Supplement.SelectedUpperRowPathMarginalNorm

/-! Both published prices for the physical reserved fold-field pair law.
Only three upper row geometries still enter the endpoint as inputs. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows
open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.BlockRows Sarkozy.UpperRecords
  Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.FiveType.TwoCoord Sarkozy.BlockInputs

namespace ReservedFold
variable {p : ℕ} [Fact p.Prime]
theorem pinned_forms (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) :
    PinnedForms p ((41/10)*(√(p:ℝ))⁻¹) ((49/10)*(√(p:ℝ))⁻¹) := by
  intro b hb PE PF hE hF f g
  apply Path.closing hp h3 W b PE PF _ _ f g
  · intro s u v
    cases s
    · exact Path.cov_star_error hp h3 W b hb false PE hE u v
    · exact Path.cov_star_error hp h3 W b hb true PF hF u v
  · intro u
    exact (Path.ref_norm_le_match hp h3 W b hb PE hE u).trans (mul_le_mul_of_nonneg_right
      (by norm_num : (100001/100000:ℝ)≤1001/1000) (FiveType.nrm_nonneg _ _))

theorem physical_reserved_forms (k : Fin 310) (hp : (bandOf k).1≤p) (h3 : p%4=3)
    (W : WeilBound (ZMod p)) (h20 : (2:ℝ)^20≤p) (n : TailNonempty p) (b : X p)
    (he : (nuOf (E n)).weight b≠0) :
    let r := (√(p:ℝ))⁻¹
    let v := (entry k).prices false .F
    let ξ := nubOf (E n) b
    let C := foldCov ξ (foldUnit (E n) (F n) b)
    FormBound ξ C ((v.cF:ℝ)*r) ∧ JointBlockLower ξ (matchCov (kernelOf (E n) (E n) b)) C ((v.joint:ℝ)*r) := by
  obtain ⟨fold,joint⟩ := physical_forms k hp W h20 n b he (pinned_forms ((RowFoldE.band_prices k).1.trans hp) h3 W)
  obtain ⟨fc,jc⟩ := Path.price_gates k
  have hr : 0≤(√(p:ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have fc' := (Rat.cast_le (K:=ℝ)).mpr fc
  have jc' := (Rat.cast_le (K:=ℝ)).mpr jc
  push_cast at fc' jc'
  exact ⟨Blocks.FormBound.mono fold (mul_le_mul_of_nonneg_right fc' hr),
    Blocks.JointBlockLower.mono joint (mul_le_mul_of_nonneg_right jc' hr)⟩
end ReservedFold

/-- The ordinary fold- and layer-field rows, and the reserved layer-field row. -/
def ThreeRows (k : Fin 310) : Prop :=
  ∀ (f : FieldTy), f≠.E → ∀ (p : ℕ) [Fact p.Prime], p%4=3 → (bandOf k).1≤p → p<(bandOf k).2 →
    WeilBound (ZMod p) → (2:ℝ)^20≤p → ∀ n : TailNonempty p,
    let W := tailFieldLaws p n
    let v := (entry k).prices
    let r := (√(p:ℝ))⁻¹
    PrimeForms true f (rowLaw2 W .E rfl f) (rowLaw2 W .F rfl f) r (v true (toFType f)) (bandOrd k f).h ∧
    (f=.L → PrimeForms false f (rowLaw1 W .E rfl f) (rowLaw1 W .F rfl f) r (v false (toFType f)) (bandRes k f).h)

theorem ThreeRows.toPhysicalRows {k : Fin 310} (H : ThreeRows k) (four : Target.FourCycle) : PhysicalRows k := by
  apply RemainingRows.toPhysicalRows _ four
  intro f he p _ h3 lo hi W h20 n
  obtain ⟨o,l⟩ := H f he p h3 lo hi W h20 n
  refine ⟨o,l,?_⟩
  rintro rfl b hb
  exact ReservedFold.physical_reserved_forms k lo h3 W h20 n b hb

end Sarkozy.RecordInduction.UpperPrime.JointRows
