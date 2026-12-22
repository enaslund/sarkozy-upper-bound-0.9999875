module

public import Supplement.SelectedMiddleL10Positive
public import Supplement.MiddleRootPrimeInputs

/-! The reduced middle-root hypotheses and the normalized single-prime nonstar
estimate on the physical one-layer chamber. -/

@[expose] public section

namespace Sarkozy.RecordInduction.MiddleRoot

open Sarkozy.Labellings Sarkozy.PartV Sarkozy.MiddlePrimeInputs
open scoped InnerProductSpace

namespace L10

/-- The remaining sharp lower bound on the actual one-layer chamber. -/
def Lower (i : Fin 33) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (hne : (injLabellings (ZMod p) cut.G).Nonempty) (u : EuclideanSpace ℝ (Half → ZMod p)),
    -((params i .one).g * (Real.sqrt p)⁻¹) * ‖u‖^2 ≤ ⟪u,Spectral.cutOp cut hne u⟫_ℝ

theorem one_iff_lower (i : Fin 33) {p : ℕ} [Fact p.Prime] (hp : pieceStart i ≤ p)
    (h3 : p % 4 = 3) (w : WeilBound (ZMod p)) : AtPrime i .one p ↔ Lower i p :=
  ⟨fun h hne u => (h hne u).1, fun lo hne u => ⟨lo hne u, Coarse.selected_positive i hp h3 w hne u⟩⟩

/-- The nonstar estimate after normalizing the physical cut kernel by its
actual partition function, uniformly across the selected 33 rows. -/
theorem normalized_nonstar_grid (i : Fin 33) {p : ℕ} [Fact p.Prime] (hp : pieceStart i ≤ p)
    (h3 : p % 4 = 3) (w : WeilBound (ZMod p)) (hne : (injLabellings (ZMod p) cut.G).Nonempty)
    (f g : (Half → ZMod p) → ℝ) :
    let μ := cut.halfLaw hne
    |μ.expect (fun x => f x * μ.expect (fun y => SpectralD.Cx.nsKer cut x y * g y))| /
      SpectralD.Cx.Z0 cut hne ≤
      ((Grid.coefficientUpper i : ℝ) / p / (1-9/(p:ℝ))) *
        Real.sqrt (μ.expect (fun x => f x^2)) * Real.sqrt (μ.expect (fun y => g y^2)) := by
  dsimp only
  have hp9 : 9 < p := by have := pieceStart_ge i; omega
  have hr : (9:ℝ) < p := by exact_mod_cast hp9
  have hpR : (0:ℝ) < p := by linarith
  have hd : 0 < 1-9/(p:ℝ) := sub_pos.mpr ((div_lt_one hpR).mpr hr)
  have hnorm := Triangles.physical_normalizer hp9.le h3 hne
  have h := Grid.physical_nonstar_grid i hp w f g
  calc _ ≤ _ := div_le_div_of_nonneg_left (abs_nonneg _) hd hnorm
       _ ≤ _ := (div_le_div_of_nonneg_right h hd.le).trans_eq (by unfold Cuts.SpecData.halfLaw; ring)

end L10

/-- Both two-layer caps, and only the lower side of the one-layer cap. -/
def ResidualAtPrime (i : Fin 33) (c : Cut) (p : ℕ) [Fact p.Prime] : Prop :=
  match c with
  | .one => L10.Lower i p
  | .chamber => AtPrime i .chamber p
  | .layer => AtPrime i .layer p

def ResidualPrimeEstimates : Prop :=
  ∀ (i : Fin 33) (p : ℕ) [Fact p.Prime], p % 4 = 3 → pieceStart i ≤ p →
    p < pieceStop i → ∀ c : Cut, ResidualAtPrime i c p

/-- The target Weil bound supplies every omitted upper inequality. -/
theorem residualPrimeEstimates_iff (w : Target.Weil) : ResidualPrimeEstimates ↔ PrimeEstimates := by
  constructor
  · intro h i p _ h3 hp hstop c
    cases c with
    | one => exact (L10.one_iff_lower i hp h3 (weilBound_of_target w p (by omega))).2 (h i p h3 hp hstop .one)
    | chamber => exact h i p h3 hp hstop .chamber
    | layer => exact h i p h3 hp hstop .layer
  · intro h i p _ h3 hp hstop c
    cases c with
    | one => exact (L10.one_iff_lower i hp h3 (weilBound_of_target w p (by omega))).1 (h i p h3 hp hstop .one)
    | chamber => exact h i p h3 hp hstop .chamber
    | layer => exact h i p h3 hp hstop .layer

end Sarkozy.RecordInduction.MiddleRoot
