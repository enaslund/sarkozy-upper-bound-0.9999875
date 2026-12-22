module

public import Supplement.SelectedUpperRowVerified
public import Supplement.SelectedUpperFELower
public import Supplement.SelectedUpperFFLower
public import Supplement.SelectedUpperDoubleChamberVerified
public import Supplement.SelectedUpperRootBandCoverage
public import Supplement.SelectedUpperELObservedLower
public import Supplement.SelectedUpperFLVerified
public import Supplement.SelectedOrbitOperators
public import Sarkozy.Cuts.PerronGate
public import Sarkozy.DLK.Basic

/-! Positive FE22 bounds at both selected anchors. Positivity of the
kernel allows the Perron bound to use translation-invariant vectors. -/
@[expose] public section

namespace Sarkozy.RecordInduction.UpperPrime.FE

open Finset Sarkozy.Labellings Sarkozy.SpectralD Sarkozy.Extraction
open scoped InnerProductSpace

variable {p : ℕ} [Fact p.Prime]

@[instance_reducible] private def translations (p : ℕ) : MulAction (Multiplicative (ZMod p)) (D.cut.Half → ZMod p) where
  smul c x i := x i + c.toAdd
  one_smul x := by funext i; exact add_zero _
  mul_smul c d x := by
    funext i
    change x i + (c.toAdd + d.toAdd) = x i + d.toAdd + c.toAdd
    abel

/-- The full FE22 cut operator satisfies the upper bound (1+(4/3)(710/p)²)
already at (p ≥ 2^{46}). -/
theorem positive (hp : 2^46 ≤ p) (hW : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hne : (injLabellings (ZMod p) D.G).Nonempty) (v : Space p) :
    ⟪v,Spectral.cutOp D hne v⟫_ℝ ≤ (1+(4/3)*(710/(p:ℝ))^2)*‖v‖^2 := by
  let : MulAction (Multiplicative (ZMod p)) (D.cut.Half → ZMod p) := translations p
  let μ := D.halfLaw hne
  let G := fun x y => Real.sqrt (μ.weight x) * (D.cutK x y / D.cutZ hne) * Real.sqrt (μ.weight y)
  have hq (u : Space p) : ⟪u,Spectral.cutOp D hne u⟫_ℝ = Cuts.quadF G u.ofLp :=
    Spectral.inner_kernelOp _ _ _ _
  have hs (u : Space p) : ‖u‖^2 = Cuts.sqn u.ofLp := EuclideanSpace.real_norm_sq_eq u
  rw [hq,hs]
  apply Cuts.perron_gate (Γ := Multiplicative (ZMod p)) G
  · intro x y
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (D.cutK_nonneg _ _) (D.cutZ_pos hne).le)) (Real.sqrt_nonneg _)
  · intro x y
    dsimp only [G]
    rw [D.cutK_symm x y]
    ring
  · intro c x y
    change Real.sqrt ((D.halfLaw hne).weight (fun i => x i+c.toAdd)) *
      (D.cutK (fun i => x i+c.toAdd) (fun i => y i+c.toAdd) / D.cutZ hne) *
      Real.sqrt ((D.halfLaw hne).weight (fun i => y i+c.toAdd)) = _
    rw [weight_shift hne c.toAdd x,weight_shift hne c.toAdd y,Cx.cutK_shift]
  · intro f hf
    let u : Space p := WithLp.toLp 2 f
    have hI : Invariant u := fun c x => hf (Multiplicative.ofAdd c) x
    exact (hq u).ge.trans ((invariant_upper hp hW h4 hne u hI).trans_eq (by rw [hs]))

/-- The printed upper FE22 envelope holds at every physical upper prime,
with its active price on either side of the route threshold. -/
theorem selected_positive (w : Target.Weil) (f : Target.FourCycle) (hp : PartV.P3 ≤ p)
    (hne : (injLabellings (ZMod p) D.G).Nonempty) (v : Space p) :
    ⟪v,Spectral.cutOp D hne v⟫_ℝ ≤ (1+((commonParams (decide (2^48 ≤ p)) .fe).B:ℝ)/p)*‖v‖^2 := by
  have h46 : 2^46 ≤ p := (show 2^46 ≤ PartV.P3 by decide +kernel).trans hp
  apply (positive h46 (weilBound_of_target w p (by omega)) (DLK.fourCycleBound f (by omega)) hne v).trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply add_le_add_right
  have hp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  by_cases hi : 2^48 ≤ p
  · rw [decide_eq_true hi]
    have hB : (1/400000000:ℚ) ≤ (commonParams true .fe).B := by decide +kernel
    have hB' : (1/400000000:ℝ) ≤ (commonParams true .fe).B :=
      (show (1/400000000:ℝ) = ((1/400000000:ℚ):ℝ) by norm_num).le.trans (Rat.cast_le.mpr hB)
    apply le_trans _ (div_le_div_of_nonneg_right hB' hp0.le)
    have hpR : (281474976710656:ℝ) ≤ p := by exact_mod_cast hi
    field_simp
    linarith
  · rw [decide_eq_false hi]
    have hB : (1/200000000:ℚ) ≤ (commonParams false .fe).B := by decide +kernel
    have hB' : (1/200000000:ℝ) ≤ (commonParams false .fe).B :=
      (show (1/200000000:ℝ) = ((1/200000000:ℚ):ℝ) by norm_num).le.trans (Rat.cast_le.mpr hB)
    apply le_trans _ (div_le_div_of_nonneg_right hB' hp0.le)
    have hpR : (140737488355328:ℝ) ≤ p := by
      exact_mod_cast (show 2^47 ≤ PartV.P3 by decide +kernel).trans hp
    field_simp
    linarith

/-- Both published FE22 envelopes on physical labellings at every selected upper prime. -/
theorem selected_cap (w : Target.Weil) (f : Target.FourCycle) (hp3 : p % 4 = 3)
    (hp : PartV.P3 ≤ p) : CommonPrimeEstimate p (decide (2^48 ≤ p)) .fe :=
  fun hne v => ⟨selected_lower w f hp3 hp hne v,selected_positive w f hp hne v⟩

end Sarkozy.RecordInduction.UpperPrime.FE

namespace Sarkozy.RecordInduction.UpperPrime

open Sarkozy.PartV Sarkozy.UpperCapsPaper Sarkozy.BlockAdapter Sarkozy.BlockRows Sarkozy.BlockInputs Sarkozy.Labellings
open scoped InnerProductSpace

/-- The upper-band inputs after discharging the common layer cuts and their
observations, all five nonroot cuts, and both LL20 and LL22 envelopes
from 2^66 and 2^67, respectively. -/
structure ResidualBandPrimeInputs : Prop where
  rows : ∀ k, JointRows.PhysicalRows k
  lowRoot : ∀ (k : Fin 310), k.val < 301 → ∀ (p : ℕ) [Fact p.Prime],
    p % 4 = 3 → (bandOf k).1 ≤ p → p < (bandOf k).2 →
      ChamberCutCap .L (ZMod 2) (params k .root).g (params k .root).B p
  layer : RootFrame.RemainingLayer
  highRoot : RootFrame.RemainingHighRoot

theorem ResidualBandPrimeInputs.toActive (h : ResidualBandPrimeInputs) (w : Target.Weil) (m : Target.MovingRoot) (f : Target.FourCycle) :
    ActiveBandPrimeInputs where
  rows := fun k => JointRows.upperRowCert_of_physical k (h.rows k)
  lowRoot := h.lowRoot
  layer := RootFrame.layer_of_remaining w m f h.layer
  common := by
    intro p _ hp hlo _ c
    cases c with
    | fe => exact FE.selected_cap w f hp hlo
    | ff => exact FF.selected_cap w f hp hlo
    | el => exact EL.selected_cap w f hp hlo
    | fl => exact FL.selected_cap w f hp hlo
    | obsG => exact EL.Observed.selectedG w f hp hlo
    | obsC => exact EL.Observed.selectedC w f hp hlo
  highRoot := RootFrame.high_of_remaining w m f h.highRoot
  nonroot := DoubleChamber.nonroot w f

end Sarkozy.RecordInduction.UpperPrime
