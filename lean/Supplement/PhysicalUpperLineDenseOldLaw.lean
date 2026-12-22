module

public import Supplement.DenseCutKernel
public import Supplement.PhysicalUpperLineDenseRawPair
public import Sarkozy.BlockInputs.UpperLayer

/-! The reference law for the dense LR/RL comparison, on the very same
physical charts as the normalized softened kernels. -/
@[expose] public section

namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge

open Finset Sarkozy.Cuts Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVLaws
open Sarkozy.PartVRecords Sarkozy.BlockAdapter Sarkozy.BlockInputs

private noncomputable abbrev cutSpec (s : Bool) := upFieldLayer (LineSwap.state s).1.field (LineSwap.state s).2.field
private noncomputable def cutChart (s : Bool) : I ≃ (cutSpec s).cut.Half :=
  (halfChart s).trans (upHalfEquiv _ _ _ (fieldGraph_upSwap _ _)).symm

private theorem old_sign (s : Bool) (i j : I) :
    (original s i j : ℝ) = ((cutSpec s).sgn (cutChart s i) (cutChart s j) : ℝ) := by
  have eq : ∀ i j : I, original s i j = (((cutSpec s).sgn (cutChart s i) (cutChart s j)):ℚ) := by
    cases s <;> decide +kernel
  exact_mod_cast eq i j

variable {p : ℕ} [Fact p.Prime] {s : Bool}

abbrev FullSites (s : Bool) := (LineSwap.state s).1.field.Obj × (LineSwap.state s).2.field.Obj × Fin 2
abbrev fullGraph (s : Bool) := fieldGraph (LineSwap.state s).1.field (LineSwap.state s).2.field (Fin 2)

def chartHalf (s : Bool) (k : Fin 2) (x : FullSites s → ZMod p) : I → ZMod p :=
  fun i => x (vertex s i k)

omit [Fact p.Prime] in
private theorem left_chart (s : Bool) (x : FullSites s → ZMod p) :
    (cutSpec s).halfL x ∘ cutChart s = chartHalf s 0 x := rfl

omit [Fact p.Prime] in
private theorem right_chart (s : Bool) (x : FullSites s → ZMod p) :
    (cutSpec s).halfR x ∘ cutChart s = chartHalf s 1 x := by
  funext i
  change x ((site s i).1,(site s i).2,(1:Fin 2)-0)=_
  rw [sub_zero]
  rfl

/-- The original graph law, pushed to the two ordered half charts. -/
noncomputable def oldPair (hn₂ : (injLabellings (ZMod p) (fullGraph s)).Nonempty) :
    FiniteLaw ((I → ZMod p) × (I → ZMod p)) :=
  (graphLaw _ hn₂).map fun x => (chartHalf s 0 x, chartHalf s 1 x)

/-- On every joint observable the signed dense reference matrix gives exactly
the old probability law. This also identifies its two physical marginals. -/
theorem oldPair_expect (hn : (injLabellings (ZMod p) (G s)).Nonempty)
    (hn₂ : (injLabellings (ZMod p) (fullGraph s)).Nonempty) (h3 : p%4=3)
    (F : (I → ZMod p) → (I → ZMod p) → ℝ) :
    (oldPair hn₂).expect (fun z => F z.1 z.2) =
    (halfLaw hn).expect (fun x => (halfLaw hn).expect (fun y =>
      Kdense (halfLaw hn) (fun i j => (original s i j : ℝ)) x y * F x y)) := by
  have transport (f : (I → ZMod p) → ℝ) :
      ((cutSpec s).halfLaw hn₂).expect (fun x => f (x ∘ cutChart s)) = (halfLaw hn).expect f := by
    rw [upHalfLaw_expect _ _ _ _ _ (fieldGraph_upRestricts _ _) hn₂ hn,←chart_law hn,FiniteLaw.expect_map]
    apply (graphLaw _ hn).expect_congr
    intro x
    apply congrArg f
    funext i
    simp [cutChart,Function.comp_def]
  have h := Kdense_cut_expect (cutSpec s) hn₂ (cutChart s) _ (halfLaw hn) (old_sign s) h3 transport F
  rw [oldPair, FiniteLaw.expect_map]
  change (graphLaw (cutSpec s).G hn₂).expect (fun y => F (chartHalf s 0 y) (chartHalf s 1 y)) = _
  simpa only [left_chart,right_chart] using h

/-- The common marginal is taken from the original two-layer law. -/
noncomputable def oldMarginal (hn₂ : (injLabellings (ZMod p) (fullGraph s)).Nonempty) :
    FiniteLaw (I → ZMod p) := (graphLaw _ hn₂).map (chartHalf s 0)

theorem oldPair_marginals (hn₂ : (injLabellings (ZMod p) (fullGraph s)).Nonempty) :
    (oldPair hn₂).map Prod.fst = oldMarginal hn₂ ∧ (oldPair hn₂).map Prod.snd = oldMarginal hn₂ := by
  constructor
  · apply law_eq_of_expect
    intro f
    rw [FiniteLaw.expect_map,oldPair,FiniteLaw.expect_map,oldMarginal,FiniteLaw.expect_map]
    rfl
  · apply law_eq_of_expect
    intro f
    rw [FiniteLaw.expect_map,oldPair,FiniteLaw.expect_map,oldMarginal,FiniteLaw.expect_map]
    have h := (cutSpec s).expect_halfL_eq_halfR hn₂ (fun x => f (x ∘ cutChart s))
    change (graphLaw (cutSpec s).G hn₂).expect (fun y => f (chartHalf s 1 y)) =
      (graphLaw (cutSpec s).G hn₂).expect (fun y => f (chartHalf s 0 y))
    simpa only [left_chart,right_chart] using h.symm

theorem oldMarginal_affine (hn₂ : (injLabellings (ZMod p) (fullGraph s)).Nonempty) (b c : ZMod p)
    (hb : quadraticChar (ZMod p) b = 1) (x : I → ZMod p) :
    (oldMarginal hn₂).weight (LE.squareAffine b hb c x) = (oldMarginal hn₂).weight x := by
  apply F7Repair.map_weight_equivariant _ (chartHalf s 0) (LE.squareAffine b hb c) (LE.squareAffine b hb c) _ (fun _ => rfl) x
  exact graphLaw_weight_affine' p (fullGraph s) hn₂ hb c

end Sarkozy.RecordInduction.UpperRepair.DenseMerge
