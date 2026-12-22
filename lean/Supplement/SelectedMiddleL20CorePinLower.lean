module

public import Supplement.SelectedMiddleL20ProtectedLower
public import Supplement.SelectedMiddleL20PrivatePinPrice

/-! Removal of the nonlinear part of all four private pins from the
selected negative chamber estimate. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20
open Finset Sarkozy.PartV Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Recentering
open Protected.PrivatePin
variable {p : ℕ} [Fact p.Prime]

/-- The remaining kernel consists of the soft rectangle, the sixteen full
core pin subtractions and the four constant private pin subtractions. -/
noncomputable def corePinKernel (x y : Full p) := Ksoft x y-Protected.singles x y+totalResidual x y

def coreEntries := Protected.pins.filter (fun e => Protected.privateSlot e.1=false)

theorem core_entries_size : coreEntries.card=16 := by decide +kernel

private def privMap (e : Fin 2×Fin 2) : Protected.Pin := (![2,3] e.1,![2,3] e.2)

private theorem priv_label (x : Full p) (i : Fin 2) : labels x (![2,3] i)=Completions.ends x.2 i := by
  fin_cases i <;> rfl

/-- Exact geometric description of the remaining kernel for every pair
of halves: sixteen full core incidences and four constant private incidences. -/
theorem corePinKernel_eq (x y : Full p) :
    corePinKernel x y=Ksoft x y-
      (∑ e∈coreEntries,if labels x e.1=labels y e.2 then Ksoft x y else 0)-
      (∑ e : Fin 2×Fin 2,if Completions.ends x.2 e.1=Completions.ends y.2 e.2 then
        Kz (Completions.ends x.2 e.1) x.1.val*Kz (Completions.ends x.2 e.1) y.1.val else 0) := by
  have hset : Protected.pins=coreEntries∪univ.image privMap := by decide +kernel
  have hdis : Disjoint coreEntries (univ.image privMap) := by decide +kernel
  have hmap : Function.Injective privMap := by decide +kernel
  let raw := fun e : Fin 2×Fin 2 => if Completions.ends x.2 e.1=Completions.ends y.2 e.2 then Ksoft x y else 0
  let cost := fun e : Fin 2×Fin 2 => if Completions.ends x.2 e.1=Completions.ends y.2 e.2 then
    Kz (Completions.ends x.2 e.1) x.1.val*Kz (Completions.ends x.2 e.1) y.1.val else 0
  have hv (e : Fin 2×Fin 2) : Protected.PrivatePin.residual e.1 e.2 x y=raw e-cost e := by
    by_cases he : Completions.ends x.2 e.1=Completions.ends y.2 e.2 <;> simp [Protected.PrivatePin.residual,raw,cost,he]
  have h := Protected.singles_eq_sum x y
  rw [hset,sum_union hdis,sum_image (fun a _ b _ => hmap (a₁:=a) (a₂:=b))] at h
  simp only [privMap,priv_label] at h
  change Protected.singles x y= _ + ∑ e,raw e at h
  rw [corePinKernel,h,totalResidual]
  simp_rw [hv]
  rw [sum_sub_distrib]
  change _ = _ - ∑ e,cost e
  ring

/-- A sufficient lower estimate after both multiple collisions and the
private-pin nonlinear errors have been paid with their certified prices. -/
def CorePinLower (i : Fin 33) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]
    (h6 : 6≤Fintype.card (ZMod p)) (f : Full p→ℝ),
    -((params i .chamber).g*(Real.sqrt p)⁻¹*Z0 h6-18087936/((p:ℝ)*(p-1))-
      privatePrice p/(L20Cap.prob (fullLaw p) Avoid))*nrm (halfLaw h6) f^2 ≤
      kernelForm (halfLaw h6) (halfLaw h6) corePinKernel f f

/-- No nonlinear private pin estimate is needed for the selected lower cap. -/
theorem lower_of_corePins (i : Fin 33) (hi : i.val<26) (hX : pieceStart i≤p) (h3 : p%4=3)
    (hs : CorePinLower i p) : Lower i p := by
  have hp := (MiddlePrimeInputs.pieceStart_ge i).trans hX
  apply lower_of_singlePins i hi hX h3
  intro _ _ h6 f
  have H := hs h6 f
  unfold corePinKernel at H
  rw [L20Cap.kernelForm_add_kernel] at H
  have err := (abs_le.mp (induced_price h3 (by omega) h6 f)).2
  linarith only [H,err]

end Sarkozy.RecordInduction.MiddleRoot.L20
