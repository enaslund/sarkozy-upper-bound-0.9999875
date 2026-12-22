module

public import Supplement.PhysicalProductionSum

/-! The product of the actual selected prices over an arbitrary set of physical atoms. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.Structured Sarkozy.TheoremC Sarkozy.RecordInduction.BlockClosing

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

/-- The sites whose three actual changes have a unit variation moment. -/
def UnitChangeSites (P : ∀ L, ScaleAtom L → Prop) : Prop :=
  ∀ L b, P L b → ∀ K, productionChangeAt H L b K → ∀ hv : 0 < totalVariation (lawDensity K),
    MixedLpBound (variationLaw _ hv) (72/params.densityExponent) 1

theorem unit_upper_tail : UnitChangeSites H upperOrTail := by
  intro L b hb K hK
  rcases hb with ⟨j,rfl⟩|⟨u,rfl⟩
  · exact production_tail_moments H L j K hK
  · exact production_upper_moments H L u K hK

noncomputable def siteChoices (P : ∀ L, ScaleAtom L → Prop) (L : ℕ) : Finset (ScaleAtom L → Bool) :=
  open Classical in univ.filter (fun f => ∀ b, f b = true → P L b)

noncomputable def sitePrice (P : ∀ L, ScaleAtom L → Prop) (left : Bool) (i : IntervalChoice) (L : ℕ) : ℝ :=
  open Classical in ∏ b, (1 + if P L b then intervalIncrementPrice H left i L b else 0)

theorem sitePrice_eq (P : ∀ L, ScaleAtom L → Prop) (left : Bool) (i : IntervalChoice) (L : ℕ) :
    (∑ f ∈ siteChoices P L, ∏ b, if f b then intervalIncrementPrice H left i L b else 1) =
      sitePrice H P left i L := by
  classical
  exact filter_product (P L) (intervalIncrementPrice H left i L)

theorem sitePrice_le (P : ∀ L, ScaleAtom L → Prop) (left : Bool) (i : IntervalChoice) (L : ℕ) :
    sitePrice H P left i L ≤ Real.exp (max (productionData H).ME.T ((productionData H).CL.S + (productionData H).CL.A)) := by
  classical
  let m (b : ScaleAtom L) := if P L b then intervalIncrementPrice H left i L b else 0
  have hm (b) : 0 ≤ m b := by dsimp only [m]; split_ifs <;> first | exact intervalIncrementPrice_nonneg H left i L b | rfl
  refine (Sarkozy.DensityChain.prod_one_add_le_exp univ m (fun b _ => hm b)).trans (Real.exp_le_exp.mpr ?_)
  exact (sum_le_sum fun b _ => show m b ≤ intervalIncrementPrice H left i L b by
    dsimp only [m]; split_ifs <;> first | rfl | exact intervalIncrementPrice_nonneg H left i L b).trans
    (intervalPrice_sum H left i L)

end Sarkozy.RecordInduction.Selected.Repair
