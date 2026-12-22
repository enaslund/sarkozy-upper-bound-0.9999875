module

public import Supplement.SelectedMiddleChamberCorePins
public import Supplement.SelectedMiddleL20CorePinPrice

/-! The remaining negative uniform chamber estimate lives on the
independent core and private-pair product, and involves only the soft
rectangle and the twenty constant pin-incidence kernels. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20
open Finset Sarkozy.PartV Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Recentering
open Protected.PrivatePin (Full fullLaw)

variable {p : ℕ} [Fact p.Prime]

private def coreCoord : Fin 4→Fin 6 := ![0,1,4,5]
private def coreMap (e : Fin 4×Fin 4) := (coreCoord e.1,coreCoord e.2)
private theorem label_core (x : Full p) (i : Fin 4) : labels x (coreCoord i)=x.1.val i := by fin_cases i <;> rfl

noncomputable def coreConstant (e : Fin 4×Fin 4) (x y : Full p) :=
  let t := x.1.val e.1
  if t=y.1.val e.2 then Protected.CorePin.incident e.2 t x.2*Protected.CorePin.incident e.1 t y.2 else 0

noncomputable def privateConstant (e : Fin 2×Fin 2) (x y : Full p) :=
  let t := Completions.ends x.2 e.1
  if t=Completions.ends y.2 e.2 then Kz t x.1.val*Kz t y.1.val else 0

/-- K_soft−B of the Section 20b proof. Here B is the sum of all twenty
full-label constant pin-incidence kernels. -/
noncomputable def constantPinKernel (x y : Full p) :=
  Ksoft x y-(∑ e,coreConstant e x y)-(∑ e,privateConstant e x y)

theorem constantPinKernel_eq (x y : Full p) :
    constantPinKernel x y=corePinKernel x y+Protected.CorePin.totalResidual x y := by
  have hset : coreEntries=univ.image coreMap := by decide +kernel
  have hmap : Function.Injective coreMap := by decide +kernel
  rw [corePinKernel_eq,hset,sum_image (fun a _ b _ => hmap (a₁:=a) (a₂:=b))]
  simp only [coreMap,label_core]
  let raw (e : Fin 4×Fin 4) := if x.1.val e.1=y.1.val e.2 then Ksoft x y else 0
  have he (e : Fin 4×Fin 4) : Protected.CorePin.residual e.1 e.2 x y=raw e-coreConstant e x y := by
    by_cases hx : x.1.val e.1=y.1.val e.2 <;> simp [Protected.CorePin.residual,raw,coreConstant,hx]
  unfold Protected.CorePin.totalResidual
  simp_rw [he]
  rw [sum_sub_distrib]
  change Ksoft x y-(∑ e,coreConstant e x y)-(∑ e,privateConstant e x y)=
    Ksoft x y-(∑ e,raw e)-(∑ e,privateConstant e x y)+((∑ e,raw e)-(∑ e,coreConstant e x y))
  ring

/-- A lower bound for the softened independent-half kernel minus only
the explicit constant pins. Its scalar already deducts all nonlinear
pin and multiple-collision prices on their respective physical laws. -/
def ConstantPinLower (i : Fin 33) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]
    (h6 : 6≤Fintype.card (ZMod p)) (f : Full p→ℝ),
    -(L20Cap.prob (fullLaw p) Avoid*((params i .chamber).g*(Real.sqrt p)⁻¹*Z0 h6-18087936/((p:ℝ)*(p-1)))-
      Protected.PrivatePin.privatePrice p-Protected.CorePin.corePrice p)*nrm (fullLaw p) f^2 ≤
      kernelForm (fullLaw p) (fullLaw p) constantPinKernel f f

theorem corePinLower_of_constantPins (i : Fin 33) (hX : pieceStart i≤p) (h3 : p%4=3) (four : Target.FourCycle)
    (hs : ConstantPinLower i p) : CorePinLower i p := by
  have hp := (MiddlePrimeInputs.pieceStart_ge i).trans hX
  intro _ _ h6 f
  let m := L20Cap.prob (fullLaw p) Avoid
  let a : ℝ := (params i .chamber).g*(Real.sqrt p)⁻¹*Z0 h6-18087936/((p:ℝ)*(p-1))
  let b := Protected.PrivatePin.privatePrice p
  let c := Protected.CorePin.corePrice p
  have hm : 0 < m := hP_pos h6
  have H := L20Cap.condLaw_lower (fullLaw p) Avoid hm constantPinKernel (c:=m*a-b-c) (hs h6) f
  change -((m*a-b-c)/m)*nrm (halfLaw h6) f^2≤kernelForm (halfLaw h6) (halfLaw h6) constantPinKernel f f at H
  have he : (m*a-b-c)/m=a-b/m-c/m := by field_simp
  have hk : constantPinKernel=fun x y : Full p => corePinKernel x y+Protected.CorePin.totalResidual x y :=
    funext (fun x => funext (constantPinKernel_eq x))
  rw [he,hk,L20Cap.kernelForm_add_kernel] at H
  have er := (abs_le.mp (Protected.CorePin.induced_price h3 (by omega) four h6 f)).2
  change _≤c/m*nrm (halfLaw h6) f^2 at er
  change -(a-b/m)*nrm (halfLaw h6) f^2≤_
  linarith only [H,er]

end Sarkozy.RecordInduction.MiddleRoot.L20

namespace Sarkozy.RecordInduction.MiddleRoot
open Sarkozy.PartV

structure ChamberConstantPinTiltedEstimates : Prop where
  uniform : ∀ (i : Fin 33) (p : ℕ) [Fact p.Prime], i.val < 26 → p%4=3 → pieceStart i ≤ p → p < pieceStop i → L20.ConstantPinLower i p
  tilted : ∀ (i : Fin 33) (p : ℕ) [Fact p.Prime], 26 ≤ i.val → p%4=3 → pieceStart i ≤ p → p < pieceStop i → AtPrime i .chamber p
  coherent : ∀ (p : ℕ) [Fact p.Prime], p%4=3 → pieceStart 32 ≤ p → p < pieceStop 32 → AtPrime 32 .layer p

/-- Four-cycle is used in the core-pin nonstar estimate. -/
theorem chamberCorePinTiltedEstimates_of_constantPins (four : Target.FourCycle) (h : ChamberConstantPinTiltedEstimates) : ChamberCorePinTiltedEstimates where
  uniform i p _ hi h3 hp hs := L20.corePinLower_of_constantPins i hp h3 four (h.uniform i p hi h3 hp hs)
  tilted := h.tilted
  coherent := h.coherent

end Sarkozy.RecordInduction.MiddleRoot
