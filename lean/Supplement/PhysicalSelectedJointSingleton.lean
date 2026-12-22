module

public import Supplement.PhysicalSelectedJointOneBlock
public import Supplement.PhysicalSelectedJointVarianceResidual

/-! Separate all singleton mean credits from the terms with at least two distinct
selected sites. The split is exact before any scalar restoration. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Function Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor
  Sarkozy.PartVLaws Sarkozy.TheoremC Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing
  Sarkozy.FourierArithmetic Sarkozy.Variance Sarkozy.TheoremCBlock Sarkozy.MainTarget Sarkozy.RecordExpansion
  Sarkozy.PaperFrame Sarkozy.TheoremCBlock.Structured

section Subsets
variable {J : Type} [Fintype J] [DecidableEq J] {X : J → Type} [∀ j,Fintype (X j)] [∀ j,DecidableEq (X j)]

def markSite (b x : J) : Bool := decide (x=b)

omit [Fintype J] in
private theorem markSite_injective : Injective (markSite (J := J)) := by
  intro x y e
  have h := congrFun e x
  simpa only [markSite,decide_eq_true_eq,eq_self,decide_true,true_eq_decide_iff] using h

omit [Fintype J] in
private theorem markSite_ne_empty (b : J) : markSite b ≠ fun _ => false := by
  intro h
  have hf := congrFun h b
  simp [markSite] at hf

/-- Boolean supports with more than one selected atom, using the unique singleton
mark of each individual atom. -/
def multiSiteSupports (J : Type) [Fintype J] [DecidableEq J] : Finset (J → Bool) :=
  (univ.erase (fun _ => false)) \ (univ.image (markSite (J := J)))

noncomputable def supportEnergy (μ k : ∀ b,SlotMeasure (X b)) (F : (∀ b,X b) → ℝ) (f : J → Bool) : ℝ :=
  diagonalIntegral (tensorLaw fun b => if f b then k b else μ b) F

private theorem supportEnergy_singleton (μ k : ∀ b,SlotMeasure (X b)) (F : (∀ b,X b) → ℝ) (b : J) :
    supportEnergy μ k F (markSite b) = insertionEnergy μ b F (k b) := by
  have he : (fun x => if markSite b x then k x else μ x) = Function.update μ b (k b) := by
    funext x
    by_cases h : x=b
    · subst x; simp [markSite]
    · simp [markSite,h,Function.update_of_ne]
  change diagonalIntegral (tensorLaw _) _ = diagonalIntegral (tensorLaw _) _
  rw [he]

theorem supportEnergy_split (μ k : ∀ b,SlotMeasure (X b)) (F : (∀ b,X b) → ℝ) :
    diagonalIntegral (tensorLaw fun b => μ b + k b) F = diagonalIntegral (tensorLaw μ) F +
      (∑ b,insertionEnergy μ b F (k b)) + ∑ f ∈ multiSiteSupports J,supportEnergy μ k F f := by
  classical
  let T := supportEnergy μ k F
  let empty : J → Bool := fun _ => false
  let marks := univ.image (markSite (J := J))
  have hm : marks ⊆ univ.erase empty := by
    intro f hf
    obtain ⟨b,_,rfl⟩ := mem_image.mp hf
    exact mem_erase.mpr ⟨markSite_ne_empty b,mem_univ _⟩
  have h₀ : T empty = diagonalIntegral (tensorLaw μ) F := by simp [T,supportEnergy,empty]
  have h₁ : ∑ f ∈ marks,T f = ∑ b,insertionEnergy μ b F (k b) := by
    rw [sum_image (fun a _ b _ h => markSite_injective h)]
    exact sum_congr rfl fun b _ => supportEnergy_singleton μ k F b
  rw [energy_add_eq_sum]
  change ∑ f,T f = _
  rw [←add_sum_erase _ T (mem_univ empty),←sum_sdiff hm]
  change T empty + ((∑ f ∈ multiSiteSupports J,T f) + ∑ f ∈ marks,T f) = _
  rw [h₀,h₁]
  ring

end Subsets

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "blocks" => paperAtomMap blockMap
local notation "Fₗ" => blockLift paperM0 blocks paperTail

/-- The full positive difference at the atom: reserved Gram and retained mean records. -/
noncomputable def retainedSiteIncrement (left : Bool) (L : ℕ) (b : ScaleAtom L) :=
  ((productionData H).GB.N₀ L b - (productionData H).R.law paperTail L b) + retainedMeanIncrement H left L b

noncomputable def retainedMultiCredit (left : Bool) (L : ℕ) (B : Finset ℤ) : ℝ :=
  ∑ f ∈ multiSiteSupports (ScaleAtom L),
    supportEnergy ((productionData H).R.law paperTail L) (retainedSiteIncrement H left L) (Fₗ L B) f

/-- Exact extraction of all one-site positive energies from the selected mean. The
remaining credit consists of simultaneous changes at distinct atoms. -/
theorem retainedTagCredit_split (left : Bool) (L : ℕ) (B : Finset ℤ) :
    retainedTagCredit H left L B = (∑ b,oneBlockEnergy H L B b (retainedSiteIncrement H left L b)) +
      retainedMultiCredit H left L B := by
  let μ := (productionData H).R.law paperTail L
  let K := retainedSiteIncrement H left L
  let N := (productionData H).GB.N₀ L
  let Q := retainedMeanIncrement H left L
  have h (b) : μ b + K b = N b + Q b := by
    change μ b + ((N b-μ b)+Q b) = _
    abel
  have tags := retainedTagExpansion H left L B
  dsimp only at tags
  rw [form_barHalf_eq_diagonal] at tags
  have hs := supportEnergy_split μ K (Fₗ L B)
  rw [funext h,tags] at hs
  have hY : (productionData H).Y L B = diagonalIntegral (tensorLaw μ) (Fₗ L B) :=
    energyFirst_eq_diagonalIntegral (fun L => (productionData H).R.law paperTail L) _ L B
  rw [←hY] at hs
  rw [add_assoc] at hs
  exact add_left_cancel hs

end Sarkozy.RecordInduction.Selected.Repair
