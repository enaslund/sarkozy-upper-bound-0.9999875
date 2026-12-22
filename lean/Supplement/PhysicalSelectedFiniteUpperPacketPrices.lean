module

public import Supplement.PhysicalSelectedFiniteUpperPacketResidual
public import Supplement.PhysicalSelectedFiniteUpperParityPrices
public import Supplement.PhysicalSelectedJointScalarWords
import all Supplement.PhysicalSelectedFiniteUpperOrientations

/-! Price all physical records of one upper orientation together, keeping
the same record set and parity as in the published exponential caps.
The middle factor retains the exact number of its orientations. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.FiniteUpper

open Filter Finset Sarkozy.Allocation Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.TheoremC Sarkozy.BlockSpecPaper
  Sarkozy.FirstStagePaper Sarkozy.MainAnchor Sarkozy.BlockAnchor Sarkozy.CancellationSteps Sarkozy.MainTarget
  Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice Sarkozy.BlockFrame Sarkozy.PartVRecords Sarkozy.Functional
  Sarkozy.TheoremCBlock Sarkozy.BracketEnergy Sarkozy.MiddleRefinement Sarkozy.DensityChain2 Sarkozy.DensityChain
  Sarkozy.IndexSupport Sarkozy.FourierArithmetic Sarkozy.EnvelopeInputs Sarkozy.RecordInduction.BlockClosing
  Sarkozy.RecordInduction.Production Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityFibre Sarkozy.Structured ChosenMiddle

set_option maxRecDepth 16384
set_option linter.constructorNameAsVariable false
set_option synthInstance.maxSize 1024
set_option exponentiation.threshold 1024

open Classical

noncomputable def orientationPrice {J : Type} [Fintype J] {T : J → Type} [∀ a,Fintype (T a)]
    (π : ∀ a,T a → ChangeType → ℝ) (κ : J → Option ChangeType) :=
  ∏ a,groupSlot (entryPrice (π a)) (κ a)

theorem orientationPrice_eq {J : Type} [Fintype J] [DecidableEq J] {T : J → Type} [∀ a,Fintype (T a)]
    (π : ∀ a,T a → ChangeType → ℝ) (κ : J → Option ChangeType) :
    orientationPrice π κ = ∑ ω∈univ.filter (fun ω : Choice T => orientation ω=κ),monomial π ω := by
  unfold orientationPrice
  have factor (a : J) : groupSlot (entryPrice (π a)) (κ a)=
      ∑ o : Option (T a × ChangeType),if o.map Prod.snd=κ a then entryPrice (π a) o else 0 :=
    (sum_local _ _).symm.trans (sum_filter _ _)
  rw [prod_congr rfl (fun a _ => factor a),Fintype.prod_sum,sum_filter]
  apply sum_congr rfl
  intro ω _
  by_cases h : orientation ω=κ
  · rw [ite_eq_left h]
    exact prod_congr rfl (fun a _ => ite_eq_left (congrFun h a))
  · rw [ite_eq_right h]
    obtain ⟨a,ha⟩ := not_forall.mp (fun q => h (funext q))
    exact prod_eq_zero (mem_univ a) (ite_eq_right ha)

/-- The orientation is nonempty, lives only at upper blocks, and has
the chosen parity of skew sites. -/
noncomputable def orientationsOn {J : Type} [Fintype J] (s : Finset J) (P : ℕ → Prop) :=
  univ.filter (fun κ : J → Option ChangeType =>
    (markedSites κ).Nonempty ∧ markedSites κ ⊆ s ∧ P (skewSites κ).card)

theorem mem_orientationsOn {J : Type} [Fintype J] {s : Finset J} {P : ℕ → Prop} {κ : J → Option ChangeType} :
    κ∈orientationsOn s P ↔ (markedSites κ).Nonempty ∧ markedSites κ ⊆ s ∧ P (skewSites κ).card := by
  simp only [orientationsOn,mem_filter,mem_univ,true_and]

noncomputable def parityOrientations (L : ℕ) (P : ℕ → Prop) :=
  orientationsOn (sites L) P

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "D" => productionData H
local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail

theorem parity_price_eq (L : ℕ) (P : ℕ → Prop) :
    (∑ κ∈parityOrientations L P,orientationPrice ((D).CL.π L) κ)=
      ∑ ω∈(words H L).filter (fun ω => P ω.skewCount),monomial ((D).CL.π L) ω := by
  simp_rw [orientationPrice_eq]
  rw [sum_fiberwise_eq_sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext ω
  simp only [words,parityOrientations,mem_orientationsOn,mem_filter,mem_univ,true_and,mem_erase,
    and_true,orientation_support,orientation_skews,Choice.support_nonempty_iff]
  tauto

/-- The existing finite-upper caps exactly price the sum of these packets,
including all exceptional labels, in each of the two parities. -/
theorem priced_orientations (bmor : Target.BMOR) (L : ℕ) :
    (∑ κ∈parityOrientations L Even,orientationPrice ((D).CL.π L) κ) ≤
      Real.exp 0.008718625886*Real.cosh 0.002868387576-1 ∧
    (∑ κ∈parityOrientations L Odd,orientationPrice ((D).CL.π L) κ) ≤
      Real.exp 0.008718625886*Real.sinh 0.002868387576 := by
  have pe : (∑ κ∈parityOrientations L Even,orientationPrice ((D).CL.π L) κ)=evenCost H L :=
    (parity_price_eq H L Even).trans (by
      unfold evenCost
      apply sum_congr _ (fun _ _ => rfl)
      ext ω; simp only [mem_filter])
  have po : (∑ κ∈parityOrientations L Odd,orientationPrice ((D).CL.π L) κ)=oddCost H L :=
    (parity_price_eq H L Odd).trans (by
      unfold oddCost
      apply sum_congr _ (fun _ _ => rfl)
      ext ω; simp only [mem_filter])
  have cap := parity_prices H bmor L
  exact ⟨pe.le.trans cap.1,po.le.trans cap.2⟩

end Sarkozy.RecordInduction.Selected.Repair.FiniteUpper
