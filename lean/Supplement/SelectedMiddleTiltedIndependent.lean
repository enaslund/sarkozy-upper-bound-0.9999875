module

public import Supplement.SelectedMiddleL20TiltAllowance

/-! An alternative set of sufficient estimates for the middle roots.
The six individual-square negative estimates concern independent softened
rectangles, with their conditioning and collision prices already proved. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot
open Sarkozy.Cuts Sarkozy.PartV Sarkozy.Recentering Sarkozy.Labellings
open Tilt.Resummed (piece)

structure IndependentTiltEstimates : Prop where
  negative : ∀ (j : Fin 6) (p : ℕ) [Fact p.Prime], p%4=3 → pieceStart (piece j)≤p →
    p<pieceStop (piece j) → L20.Tilted.IndependentLower j p
  positive : ∀ (j : Fin 6) (p : ℕ) [Fact p.Prime], p%4=3 → pieceStart (piece j)≤p →
    p<pieceStop (piece j) → ∀ (hn : (injLabellings (ZMod p) L20.cut.G).Nonempty)
      (f : (L20.Half→ZMod p)→ℝ),
      kernelForm (L20.cut.halfLaw hn) (L20.cut.halfLaw hn)
          (BlockInputs.wKer L20.cut hn (weight p (Selected.root (piece j)))) f f ≤
        (1+((params (piece j) .chamber).B:ℝ)/p)*nrm (L20.cut.halfLaw hn) f^2
  coherentChamber : ∀ (p : ℕ) [Fact p.Prime], p%4=3 → pieceStart 32≤p → p<pieceStop 32 →
    AtPrime 32 .chamber p
  coherentLayer : ∀ (p : ℕ) [Fact p.Prime], p%4=3 → pieceStart 32≤p → p<pieceStop 32 →
    AtPrime 32 .layer p

theorem tiltedChamberCoherentEstimates_of_independent (w : Target.Weil) (ao : Target.AhlgrenOno)
    (four : Target.FourCycle) (h : IndependentTiltEstimates) : TiltedChamberCoherentEstimates where
  coherent := h.coherentLayer
  tilted i p _ hi h3 hp hs := by
    by_cases hc : i=32
    · subst i; exact h.coherentChamber p h3 hp hs
    have h32 : i.val≠32 := fun e => hc (Fin.ext e)
    let j : Fin 6 := ⟨i.val-26,by omega⟩
    have e : piece j=i := Fin.ext (show 26+(i.val-26)=i.val by omega)
    rw [←e] at hp hs ⊢
    intro hn f
    exact ⟨L20.Tilted.selected_lower j hp h3 w ao four (h.negative j p h3 hp hs) hn f,
      h.positive j p h3 hp hs hn f⟩

end Sarkozy.RecordInduction.MiddleRoot
