module

public import Supplement.SelectedMiddleL20Upper
public import Supplement.SelectedMiddleL20PinOverlap

/-! Transport of a lower bound on the twenty single-pin kernel to the
published uniform two-layer chamber operator. The simultaneous pins are
controlled unconditionally on the actual induced half. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20
open Sarkozy.PartV Sarkozy.Cuts Sarkozy.Labellings Sarkozy.L20Cap Sarkozy.Recentering

variable {p : ℕ} [Fact p.Prime]

/-- Residual single-pin inequality before normalizing the physical cut. -/
def SinglePinLower (i : Fin 33) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]
    (h6 : 6≤Fintype.card (ZMod p)) (f : Protected.Source (ZMod p)→ℝ),
    -((params i .chamber).g*(Real.sqrt p)⁻¹*Z0 h6-18087936/((p:ℝ)*(p-1)))*
      nrm (halfLaw h6) f^2 ≤
      kernelForm (halfLaw h6) (halfLaw h6) (fun x y => Ksoft x y-Protected.singles x y) f f

/-- The full negative Rayleigh estimate follows from the physical single-pin
kernel estimate, with the certified simultaneous-collision price. -/
theorem lower_of_singlePins (i : Fin 33) (hi : i.val<26) (hX : pieceStart i≤p) (h3 : p%4=3)
    (hs : SinglePinLower i p) : Lower i p := by
  intro hn f
  have hp := (MiddlePrimeInputs.pieceStart_ge i).trans hX
  let _ := coreT_nonempty (JointRows.PaleyGauss.chi_neg_one h3) (by rw [ZMod.ringChar_zmod_n]; omega)
    (by rw [ZMod.card]; omega)
  let _ : Nonempty (PairT (ZMod p)) := pairT_nonempty
  have h6 : 6≤Fintype.card (ZMod p) := by rw [ZMod.card]; omega
  have hr : Selected.root i = .uniform := by unfold Selected.root pieceRoot; simp only [hi, ↓reduceIte]
  rw [hr,uniform_form h3 hn h6,norm hn h6 f]
  have hnz : 0<Z0 (F:=ZMod p) h6 := by
    rw [←normalizer h3 hn h6]
    exact mul_pos (by norm_num) (cut.cutZ_pos hn)
  let ν := halfLaw (F:=ZMod p) h6
  let u := f ∘ physical
  have he := (abs_le.mp (Protected.overlap_form (JointRows.PaleyGauss.chi_neg_one h3) h6 u u)).1
  rw [ZMod.card] at he
  have hK : K0 (F:=ZMod p) = fun x y => (Ksoft x y-Protected.singles x y)+(Protected.singles x y-collK x y) := by
    funext x y; rw [K0_eq]; ring
  change _ ≤ kernelForm ν ν (fun x y => K0 x y / Z0 h6) u u
  rw [kernelForm_div_kernel,le_div_iff₀ hnz,hK,kernelForm_add_kernel]
  have hadd := add_le_add (hs h6 u) he
  apply le_trans _ hadd
  dsimp only [ν,u]
  ring_nf
  exact le_rfl

end Sarkozy.RecordInduction.MiddleRoot.L20
