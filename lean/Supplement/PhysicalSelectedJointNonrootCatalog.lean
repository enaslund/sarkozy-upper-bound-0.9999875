module

public import Supplement.PhysicalSelectedJointClassGain
public import Sarkozy.OpsVariance.RestorationFrame

/-! The actual 72-slot laws occurring in the nonroot part of each selected middle
reference. Both two-layer constants are good, because the two layers are distinct. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PartVRecords Sarkozy.Labellings Sarkozy.TheoremC
  Sarkozy.MiddleComparison Sarkozy.SignedComponents Sarkozy.RecordExpansion Sarkozy.BlockSpecPaper
  Sarkozy.FirstStagePaper Sarkozy.MiddleRecords Sarkozy.MainAnchor Sarkozy.OpsVariance
  Sarkozy.EnvelopeEnergiesPaper Sarkozy.RecordInduction.Production

def nonrootBad (i : MidIdx) : Bool := !i.1 && decide (i.2.1=.C)

private def repeats {O : Type} [Fintype O] [DecidableEq O] (p : Slot → O) : Prop :=
  ∃ a b : O,a ≠ b ∧ 12 ≤ (univ.filter fun s => p s = a).card ∧ 12 ≤ (univ.filter fun s => p s = b).card

set_option maxHeartbeats 0 in
private theorem two_repeats : ∀ t : PType,t ≠ .L → ∀ k : t.Pat,repeats (midEmission (t.pat k)) := by
  unfold repeats
  decide +kernel

set_option maxHeartbeats 0 in
private theorem one_repeats : ∀ t : PType,t ≠ .C → ∀ k : t.Pat,repeats (midDiagEmission (t.pat k)) := by
  unfold repeats
  decide +kernel

variable {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ j, Fact (pr j).Prime]

private theorem emitted_moment {O : Type} [Fintype O] [DecidableEq O] (hp : ∀ j, 64 ≤ pr j)
    (G : OrientedGraph O) (hne : ∀ j,(injLabellings (ZMod (pr j)) G).Nonempty) (p : Slot → O)
    (hr : repeats p) : MixedLpBound (emit (blockGraphLaw pr G hne) p) 66 1 := by
  apply mixedLpBound_emit_tensor (fun j => graphLaw G (hne j)) _ (by norm_num)
  obtain ⟨a,b,hab,ha,hb⟩ := hr
  intro j
  have h64 := hp j
  have h := graphLaw_two_labels (by omega : pr j ≠ 2) (by exact_mod_cast h64) G (hne j) p hab
    (by decide : 0 < 12) ha hb
  norm_num at h
  exact h

/-- All nonroot components except the two one-layer constant tags have a unit
66-moment, including the one-layer long record and the two-layer constant tags. -/
theorem nonroot_good_moment (hp : ∀ j,64 ≤ pr j) (hn : MiddleNonempty pr)
    (ρ : FiniteLaw (ZMod 6 × Fin 2 → PartV.BlockLabel pr)) (i : MidIdx) (hi : i ≠ OpsVariance.rootIdx)
    (hbad : nonrootBad i = false) : MixedLpBound (midComponent (middleBlockFieldLaws pr hn ρ) i) 66 1 := by
  rcases i with ⟨s,⟨t,k⟩⟩
  cases s with
  | false =>
    have hm : t ≠ .C := by simpa only [nonrootBad,Bool.not_false,Bool.true_and,decide_eq_false_iff_not] using hbad
    have hrep := one_repeats t hm k
    cases t <;> first | contradiction | exact emitted_moment pr hp _ _ _ hrep
  | true =>
    have hm : t ≠ .L := by
      rintro rfl
      exact hi (by cases k; rfl)
    have hrep := two_repeats t hm k
    cases t <;> first | contradiction | exact emitted_moment pr hp _ _ _ hrep

theorem nonroot_uniform (hn : MiddleNonempty pr) (ρ : FiniteLaw (ZMod 6 × Fin 2 → PartV.BlockLabel pr))
    (i : MidIdx) (hi : i ≠ OpsVariance.rootIdx) :
    HasUniformMarginals (midComponent (middleBlockFieldLaws pr hn ρ) i) := by
  intro v f
  rcases i with ⟨s,⟨t,k⟩⟩
  cases s <;> cases t <;> first
    | exact (hi (by cases k; rfl)).elim
    | rw [midComponent,expect_emit]; exact blockGraphLaw_vertex_uniform pr _ _ _ _

end Sarkozy.RecordInduction.Selected.Repair.ChosenMiddle
