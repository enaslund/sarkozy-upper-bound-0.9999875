module

public import Supplement.SelectedMiddleL20RectangleBound

/-! For the 26 uniform chamber records only a scalar comparison with the saved row remains.
The other seven chamber records and the coherent layer retain their original prime estimates. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20
open Sarkozy.PartV Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Recentering
open Protected.PrivatePin (fullLaw)
open Protected.Features.Schur

/-- All operators and arbitrary test functions have been eliminated. The actual masses and
averages in this scalar inequality still require quantitative control for the selected rows. -/
def SchurRow (i : Fin 33) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))] (h6 : 6≤Fintype.card (ZMod p)),
    price p (rectPrice p)≤
      (((p : ℝ) - 4) * (p - 5) / ((p : ℝ) * (p - 1)))*
        ((params i .chamber).g*(Real.sqrt p)⁻¹*Z0 h6-18087936/((p:ℝ)*(p-1)))-
        Protected.PrivatePin.privatePrice p-Protected.CorePin.corePrice p

theorem constantPinLower_of_schurRow {p : ℕ} [Fact p.Prime] (i : Fin 33) (hX : pieceStart i ≤ p)
    (h3 : p % 4 = 3) (w : Target.Weil) (ao : Target.AhlgrenOno) (four : Target.FourCycle)
    (row : SchurRow i p) : ConstantPinLower i p := by
  intro _ _ h6 f
  have hp := (MiddlePrimeInputs.pieceStart_ge i).trans hX
  have h := lower h3 hp w ao (c:=rectPrice p) (Real.sqrt_nonneg _) (rectangle_bound hp h3 w four) f
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply neg_le_neg
  change _≤prob ((coreLaw (F:=ZMod p)).product pairLaw) Avoid*_ -_ -_
  rw [hP_eq,ZMod.card]
  exact row h6

end Sarkozy.RecordInduction.MiddleRoot.L20

namespace Sarkozy.RecordInduction.MiddleRoot
open Sarkozy.PartV

structure ChamberSchurTiltedEstimates : Prop where
  uniform : ∀ (i : Fin 33) (p : ℕ) [Fact p.Prime], i.val < 26 → p % 4 = 3 → pieceStart i ≤ p → p < pieceStop i → L20.SchurRow i p
  tilted : ∀ (i : Fin 33) (p : ℕ) [Fact p.Prime], 26 ≤ i.val → p % 4 = 3 → pieceStart i ≤ p → p < pieceStop i → AtPrime i .chamber p
  coherent : ∀ (p : ℕ) [Fact p.Prime], p % 4 = 3 → pieceStart 32 ≤ p → p < pieceStop 32 → AtPrime 32 .layer p

theorem chamberConstantPinTiltedEstimates_of_schur (w : Target.Weil) (ao : Target.AhlgrenOno) (four : Target.FourCycle)
    (h : ChamberSchurTiltedEstimates) : ChamberConstantPinTiltedEstimates where
  uniform i p _ hi h3 hX hstop := L20.constantPinLower_of_schurRow i hX h3 w ao four (h.uniform i p hi h3 hX hstop)
  tilted := h.tilted
  coherent := h.coherent

end Sarkozy.RecordInduction.MiddleRoot
